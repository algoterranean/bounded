"""Exact affine fibers and nonuniform but convergent actual native tail macro."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
A=cnf([[-1]]);B=cnf([[2]]);F=A+B
P=cnf([[1,-1]]);T=cnf([[1,-1,1]])
def pad(n):
    k=next(k for k in range(8) if n>=33*k and (n-33*k)%24==0)
    return T*k+P*((n-33*k)//24)
L=R=480;N=1200;H=(N+2)**2
positions=(len(A)+6,len(A)+len(cnf([[3]]))+6);last=positions[-1]+1
states=[('start0',),('start1',)]+[('scan',p,m) for p in range(last+1) for m in (-1,0,1)]+[('feat',positions[-1],m) for m in (0,1)]+[('branch',0),('branch',1)]
ids={s:i for i,s in enumerate(states)};q=len(states)
def row(s,i,a,b):
    z=states[s]
    if z==('start0',):return ids[('start1',)],a,b,1,1,1,1
    if z==('start1',):return ids[('scan',0,-1)],a,b,2,1,1,2
    if z[0]=='branch':return q,a,b,1,1,1,0
    if z[0]=='feat':
        _,p,m=z;return ids[('scan',p,-1)],a,b,2,1,1,1+m
    _,p,m=z
    if i==3:
        # Genuine nonlinear work write and nonuniform destination; both
        # branches finish one later row at same elapsed with no appends.
        return ids[('branch',int(a==1))],int(a==1 and b==1),b,1,1,1,0
    p=min(last,p+1)
    if p==positions[0] and i in (1,2):
        bit=2-i;return ids[('scan',p,bit)],bit,b,2,1,1,1+bit
    if p==positions[1] and i in (1,2) and m in (0,1):
        bit=2-i;return ids[('feat',p,m&bit)],a,bit,1,1,1,1+bit
    return ids[('scan',p,m)],a,b,2,1,1,0
e=table(q,row);q,rs=read_table(e)
def vec(a,b):return (1<<a)|(1<<(3+b))
def trits(X):return (X&7).bit_length()-1,(X>>3).bit_length()-1
def step(C,scan):
    s,i,t,X=C;a,b=trits(X)
    d,aa,bb,di,dj,dk,x=rs[((s*4+scan)*3+a)*3+b]
    assert dj==dk==1
    return (d,min(N+1,max(0,i+di-1)),t+1,vec(aa,bb)),('' if not x else str(x-1))
def native(G):
    raw=[0]+[int(x)+1 for x in G]+[3]
    C=(0,0,0,vec(0,0));out='';tail=None;keys=[]
    while C[2]<H and C[0]<q:
        if C[1]==L+R+1 and tail is None:tail=C
        C,S=step(C,raw[C[1]]);out+=S
        if tail is not None:keys.append((C[:3],S))
    assert C[0]==q and V(G,out) and tail is not None
    return tail,C,out,keys
cases=[]
for x,y in product((0,1),repeat=2):
    left=A+cnf([[(3 if x else -3)],[(4 if y else -4)]])
    right=B+cnf([[-5,3],[-5,4],[5,-3,-4]])
    G=left+pad(L-len(left))+right+pad(R-len(right))+pad(N-L-R)
    assert len(G)==N and V(G,'01'+str(x)+str(y)+str(x&y))
    st,en,S,keys=native(G);assert S=='01'+str(x)+str(y)+str(x&y)
    cases.append((G,st,en,S,keys))
assert len({v[1][:3] for v in cases})==1
assert len({v[2][:3] for v in cases})==1
assert len({v[1][-1] for v in cases})==4
assert len({v[4][-2][0] for v in cases})==2
# Exact affine fiber and image operations, no full-chart enumeration. This
# finite source's invariant support is one cell on each tape (other blank).
def basis(vs):
    B={}
    for x in vs:
        while x:
            p=x.bit_length()-1
            if p in B:x^=B[p]
            else:B[p]=x;break
    return tuple(B[p] for p in sorted(B,reverse=True))
def span(B,x):
    for v in B:
        if x.bit_length()==v.bit_length():x^=v
    return x==0
def hull(vs):
    a=next(iter(vs));return a,basis(x^a for x in vs)
def contains(A,Z):return span(A[1],A[0]^Z[0]) and all(span(A[1],v) for v in Z[1])
def fiber(A,proj,p):
    # Eliminate projected generator columns carrying full-vector witness;
    # zero projection columns yield full-vector kernel directions.
    a,B=A;D={};K=[]
    for b in B:
        u=proj(b);v=b
        while u:
            k=u.bit_length()-1
            if k in D:u^=D[k][0];v^=D[k][1]
            else:D[k]=(u,v);break
        if u==0:K.append(v)
    u=proj(a)^p;v=a
    while u:
        k=u.bit_length()-1
        if k not in D:return None
        u^=D[k][0];v^=D[k][1]
    return v,basis(K)
def image_constant(A,w):return w,() # both entire stored fields overwritten
def normalize(pieces):
    out=list(set(pieces))
    while True:
        done=False
        for i,A in enumerate(out):
            for j,C in enumerate(out):
                if i>=j:continue
                if contains(A,C):out.pop(j);done=True;break
                if contains(C,A):out.pop(i);done=True;break
                if A[1]==C[1]:
                    # Parallel distinct cosets union exactly affine over F2.
                    M=A[0],basis((*A[1],A[0]^C[0]))
                    out.pop(j);out.pop(i);out.append(M);done=True;break
            if done:break
        if not done:return out
entry=cases[0][1][:3];chart=hull({v[1][-1] for v in cases});assert len(chart[1])==2
known={i:int(cases[0][0][i-1])+1 for i in range(L+R+1,N+1)};known[N+1]=3
def compile_tail(cap):
    live={(entry[0],entry[1],entry[2],''):[chart]};completed=set();peak=1
    while live:
        new=defaultdict(list)
        for (s,i,t,S),pieces in live.items():
            assert i in known
            for A0 in pieces:
                for a,b in product(range(3),repeat=2):
                    p=vec(a,b);Z=fiber(A0,lambda x:x,p)
                    if Z is None:continue
                    d,aa,bb,di,dj,dk,x=rs[((s*4+known[i])*3+a)*3+b]
                    assert dj==dk==1
                    j=min(N+1,max(0,i+di-1));u=t+1;V0=S+('' if not x else str(x-1))
                    C=image_constant(Z,vec(aa,bb))
                    if d>=q:
                        completed.add(('terminal',d==q,u-entry[2],V0))
                    elif u>=H:completed.add(('timeout',False,u-entry[2],V0))
                    else:
                        assert j in known
                        new[d,j,u,V0].append(C)
        live={key:normalize(values) for key,values in new.items()}
        count=sum(map(len,live.values()));peak=max(peak,count)
        if count>cap:return 'budget',set(live),peak
    assert len(completed)==1
    return ('ok',next(iter(completed)),peak)
ok,desc,peak=compile_tail(2);assert ok=='ok' and desc==('terminal',True,cases[0][2][2]-entry[2],'') and peak==2
status,keys,peak1=compile_tail(1);assert status=='budget' and len(keys)==2
actualkeys={v[4][-2][0]+('',) for v in cases};assert keys==actualkeys
# Nonaffine write dependence of the genuine four old wall rows.
inp=0;out=0
wallstate=ids[('scan',last,-1)]
for a,b in product((0,1),repeat=2):
    d,aa,bb,*_=rs[((wallstate*4+3)*3+a)*3+b]
    inp^=vec(a,b)|64;out^=vec(aa,bb)
assert inp==0 and out!=0
print('convergent exact fibers:',len(cases),'actual positive native feature histories, common tail duration',desc[2],'nonaffine writes and distinct old states; B=2 certified, B=1 genuine key obstruction')
