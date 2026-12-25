"""D496 actual source rectangle incidence and witnessed donor-conflict controls."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
P=cnf([[1,-1]]);N=cnf([[-1,1]])
P2=cnf([[2,-2]]);T=cnf([[1,-1,1]])
width=300
# A genuine native source stores the first two clause-order bits then outputs
# them at the true right wall; all raw sample clauses are tautological.
states=[(pos,a,b) for pos in range(32) for a,b in product((0,1),repeat=2)]
q0=len(states);q=q0+4
def row(s,i,a,b):
    if s>=q0:return q,a,b,1,1,1,1+((s-q0)&1)
    pos,x,y=states[s]
    if i==0:return 0,a,b,2,1,1,0
    if i==3:return q0+2*x+y,a,b,1,1,1,1+x
    pos=min(pos+1,31)
    if pos==6:x=i-1
    if pos==30:y=i-1
    return states.index((pos,x,y)),a,b,2,1,1,0
e=table(q,row);assert read_table(e) is not None
def target(F):
    b=next(b for b in range(8) if (width-len(F))%3==0 and (width-len(F)-33*b)%24==0)
    return F+T*b+P*((width-len(F)-33*b)//24)
def hist(F,cut):
    q,rs=read_table(e);G=target(F);raw=[0]+[int(x)+1 for x in G]+[3]
    i=s=a=b=0;R=[];out=''
    for _ in range((len(G)+2)**2):
        d,aa,bb,di,dj,dk,x=rs[((s*4+raw[i])*3+a)*3+b]
        j=min(len(raw)-1,max(0,i+di-1))
        R.append((i,j,s,d,raw[i],x))
        if x:out+=str(x-1)
        i,s,a,b=j,d,aa,bb
        if s>=q:break
    assert s==q and V(G,out)
    # compressed event observations and actual source-state cut transcript
    E=[];sig=[];t=0;n=len(F)
    while t<len(R):
        base=R[t][0]<=n;pos=R[t][0];z=t
        while z<len(R):
            old,new,st,d,sc,x=R[z];z+=1
            if d>=q or (base and old!=new) or (not base and new<=n):break
        d=R[z-1][3];j=R[z-1][1]
        act='accept' if d==q else 'reject' if d>=q else 'return' if not base else 'R' if j>pos else 'L'
        rec=(pos if base else 'tail',R[t][4] if base else ('tail',n,0),z-t,''.join(str(x-1) for *_,x in R[t:z] if x),act)
        E.append((pos<=cut,rec))
        if d<q and (pos<=cut)!=(j<=cut):sig.append(d)
        t=z
    return tuple(rec for left,rec in E if left),tuple(rec for left,rec in E if not left),tuple(sig),tuple(E)
L=[a+b for a,b in product((P,N),repeat=2)]
R=[P2+a+b for a,b in product((P,N),repeat=2)]
cut=len(L[0])
H={(i,j):hist(u+v,cut) for i,u in enumerate(L) for j,v in enumerate(R)}
rowkeys=sorted({(i,h[0]) for (i,j),h in H.items()},key=str)
colkeys=sorted({(j,h[1]) for (i,j),h in H.items()},key=str)
M=[[0]*len(colkeys) for _ in rowkeys]
for (i,j),(l,r,sig,E) in H.items():M[rowkeys.index((i,l))][colkeys.index((j,r))]=1
def gf2rank(M):
    piv={}
    for row in M:
        x=sum(v<<j for j,v in enumerate(row))
        while x:
            j=x.bit_length()-1
            if j not in piv:piv[j]=x;break
            x^=piv[j]
    return len(piv)
rank=gf2rank(M);assert rank==4
groups=defaultdict(set)
for ij,h in H.items():groups[h[2]].add(ij)
assert len(groups)==4 and all(len(s)==1 for s in groups)
# Actual source-state transcript rectangles, each rank-one contribution.
for sig,G in groups.items():
    a={i for i,j in G};b={j for i,j in G}
    assert G==set(product(a,b))
    for i in a:assert len({H[i,j][0] for j in b})==1
    for j in b:assert len({H[i,j][1] for i in a})==1
# Partial grid: diagonal plus every directed upper mix; actual observed mismatch edges.
observed={(i,j):H[i,j] for i in range(4) for j in range(i,4)}
edges=0
for i in range(4):
    for j in range(i+1,4):
        donorL=observed[i,i][0];donorR=observed[j,j][1]
        actual=observed[i,j]
        assert donorL==actual[0] and donorR!=actual[1]
        edges+=1
assert edges==6
# total duration rank is one although joint incidence rank is four.
D=[[sum(z[1][2] for z in H[i,j][3])%2 for j in range(4)] for i in range(4)]
assert gf2rank(D)==1
print('actual successful words',len(H),'joint incidence rank',rank,'actual source transcripts',len(groups),'partial samples',len(observed),'splice conflicts',edges,'duration rank mod2',gf2rank(D))
