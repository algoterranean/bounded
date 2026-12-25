"""D504 actual native two-pass hole obstruction versus low-rank completion."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
P=cnf([[1,-1]]);N=cnf([[-1,1]]);T33=cnf([[1,-1,1]])
width=300;cut=72
leftpos=(6,30,54);rightpos=(78,102,126)
states=[]
for pos in range(128):
    la=sum(x<=pos for x in leftpos);rb=sum(x<=pos for x in rightpos)
    states.extend(('scan',pos,a,b) for a in range(1<<la) for b in range(1<<rb))
states += [('rw',t,b) for t in range(8) for b in range(8)]
states += [('back',b) for b in range(8)]
states += [('lw',t) for t in range(8)]
ids={s:i for i,s in enumerate(states)};q=len(states)
def row(s,i,a,b):
    st=states[s];mode=st[0]
    if mode=='scan':
        _,pos,x,y=st
        if i==0:return 0,a,b,2,1,1,0
        if i==3:
            return ids[('rw',x-1,y)] if x else ids[('back',y)],a,b,1 if x else 0,1,1,0
        pos=min(pos+1,127)
        if pos in leftpos:x=2*x+i-1
        if pos in rightpos:y=2*y+i-1
        return ids[('scan',pos,x,y)],a,b,2,1,1,0
    if mode=='rw':
        _,t,y=st
        return ids[('rw',t-1,y)] if t else ids[('back',y)],a,b,1 if t else 0,1,1,0
    if mode=='back':
        _,y=st
        if i==0:return ids[('lw',y-1)] if y else q,a,b,1,1,1,0 if y else 1
        return s,a,b,0,1,1,0
    _,t=st
    return ids[('lw',t-1)] if t else q,a,b,1,1,1,0 if t else 1
e=table(q,row);assert read_table(e) is not None
def half(a):return ''.join(N if x=='1' else P for x in f'{a:03b}')
def hist(a,b):
    F=half(a)+half(b);delta=width-len(F)
    z=next(z for z in range(8) if (delta-33*z)%24==0)
    G=F+T33*z+P*((delta-33*z)//24);assert len(G)==width
    q,rs=read_table(e);raw=[0]+[int(x)+1 for x in G]+[3]
    i=s=A=B=0;R=[];out=''
    for _ in range((width+2)**2):
        d,aa,bb,di,dj,dk,x=rs[((s*4+raw[i])*3+A)*3+B]
        assert dj==dk==1
        j=min(len(raw)-1,max(0,i+di-1))
        R.append((i,j,d,raw[i],x))
        if x:out+=str(x-1)
        i,s,A,B=j,d,aa,bb
        if s>=q:break
    assert s==q and out=='0' and V(G,out)
    t=0;E=[];cross=0;n=len(F)
    while t<len(R):
        pos=R[t][0];base=pos<=n;z=t
        while z<len(R):
            old,new,d,_,_=R[z];z+=1
            if d>=q or (base and old!=new) or (not base and new<=n):break
        _,j,d,_,_=R[z-1]
        act='accept' if d==q else 'reject' if d>=q else 'return' if not base else 'R' if j>pos else 'L'
        rec=(pos if base else 'tail',R[t][3] if base else 'lambda',z-t,''.join(str(x-1) for *_,x in R[t:z] if x),act)
        E.append((pos<=cut,rec))
        if d<q and (pos<=cut)!=(j<=cut):cross+=1
        t=z
    assert cross==2
    return tuple(x for side,x in E if side),tuple(x for side,x in E if not side),len(R)
H={(4,j):hist(4,j) for j in range(4)}
H.update({(i,4):hist(i,4) for i in range(4)})
RL=len({H[4,j][0] for j in range(4)});RR=len({H[i,4][1] for i in range(4)})
assert RL==RR==4
# Observed splice-conflict graph: the two cliques only (cross-spoke mixes absent).
edges=0
keys=list(H)
for a in range(len(keys)):
    i,j=keys[a]
    for b in range(a+1,len(keys)):
        u,v=keys[b];bad=False
        if (i,v) in H:bad|=H[i,v][:2]!=(H[i,j][0],H[u,v][1])
        if (u,j) in H:bad|=H[u,j][:2]!=(H[u,v][0],H[i,j][1])
        edges+=bool(bad)
assert edges==12
# Unrestricted low-rank completion from four intentionally overlapping rectangles.
rows=list({(i,z[0]) for (i,j),z in H.items()})
cols=list({(j,z[1]) for (i,j),z in H.items()})
M=[[0]*len(cols) for _ in rows]
for a in range(4):
    U=[rows.index((4,H[4,a][0])),rows.index((a,H[a,4][0]))]
    Vv=[cols.index((a,H[4,a][1])),cols.index((4,H[a,4][1]))]
    for i in U:
        for j in Vv:M[i][j]^=1
for (u,v),z in H.items():
    for i,(u2,l) in enumerate(rows):
        for j,(v2,r) in enumerate(cols):
            if u2==u and v2==v:
                assert M[i][j]==int((l,r)==z[:2])
piv={}
for row0 in M:
    x=sum(v<<j for j,v in enumerate(row0))
    while x:
        j=x.bit_length()-1
        if j not in piv:piv[j]=x;break
        x^=piv[j]
assert len(piv)<=4
hole=hist(4,4) # optional positive acquisition by explicit zero witness
print('actual spoke histories',len(H),'cross count',2,'conflict edges',edges,'completion rank',len(piv),'hole-local palette lower',RL+RR-1,'optional hole success time',hole[2])
