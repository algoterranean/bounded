"""Genuine punctured old tape flat and exact same-key quotient merge."""
from pathlib import Path
from itertools import product,combinations
from functools import reduce
from operator import xor
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
A=cnf([[-1]]);B=cnf([[2]]);F=A+B
P=cnf([[1,-1]]);T=cnf([[1,-1,1]])
def pad(n):
    k=next(k for k in range(8) if n>=33*k and (n-33*k)%24==0)
    return T*k+P*((n-33*k)//24)
L=R=480;N=1200;H=(N+2)**2
pos=[len(A)+sum(len(cnf([[v]])) for v in range(3,j))+6 for j in (3,4,5)]
last=pos[-1]+1
states=[('start0',),('start1',)]+[('scan',p,m) for p in range(last+1) for m in (-1,0,1)]+[('feat',pos[-1],b) for b in (0,1)]+[('tail',k,b) for k in range(3) for b in (0,1)]+[('delay',)]
ids={s:i for i,s in enumerate(states)};q=len(states)
def row(s,i,a,b):
    z=states[s]
    if z==('start0',):return ids[('start1',)],a,b,1,1,1,1
    if z==('start1',):return ids[('scan',0,-1)],a,b,2,1,1,2
    if z==('delay',):return q,a,b,1,1,1,0
    if z[0]=='tail':
        _,k,m=z;ok=m&int(a==1)
        if k:return ids[('tail',k-1,ok)],a,b,1,0,1,0
        return (ids[('delay',)] if ok else q),a,b,1,1,1,0
    if z[0]=='feat':
        _,p,m=z;return ids[('scan',p,-1)],a,b,2,1,1,1+m
    _,p,m=z
    if i==3:return ids[('tail',2,1)],a,b,1,0,1,0
    p=min(last,p+1)
    if p in pos and i in (1,2):
        bit=2-i
        if p==pos[0]:return ids[('scan',p,bit)],bit,b,2,2,1,1+bit
        if m in (0,1):
            if p==pos[1]:return ids[('scan',p,m&bit)],bit,b,2,2,1,1+bit
            return ids[('feat',p,m&bit)],bit,b,1,2,1,1+bit
    return ids[('scan',p,m)],a,b,2,1,1,0
e=table(q,row);q,rs=read_table(e);W=4
def blank():return sum(1<<(3*j) for j in range(2*W))
def trit(X,j):return ((X>>(3*j))&7).bit_length()-1
def write(X,j,b):return (X&~(7<<(3*j)))|(1<<(3*j+b))
def native(G):
    raw=[0]+[int(c)+1 for c in G]+[3]
    s=i=p=r=t=0;X=blank();out='';tail=None;tailout=''
    while s<q and t<H:
        if i==L+R+1 and tail is None:tail=(s,i,p,r,t,X)
        d,a,b,di,dj,dk,x=rs[((s*4+raw[i])*3+trit(X,p))*3+trit(X,W+r)]
        X=write(write(X,p,a),W+r,b)
        s,i,p,r,t=d,min(N+1,max(0,i+di-1)),max(0,p+dj-1),max(0,r+dk-1),t+1
        assert p<W and r<W
        if x:
            out+=str(x-1)
            if tail is not None:tailout+=str(x-1)
    assert s==q and V(G,out) and tail is not None
    return tail,(t-tail[4],tailout,True),out
actual={}
for x in product((0,1),repeat=3):
    left=A+cnf([[(j+3)*(1 if x[j] else -1)] for j in range(3)])
    right=B+cnf([[-6,3],[-6,4],[-6,5],[6,-3,-4,-5]])
    G=left+pad(L-len(left))+right+pad(R-len(right))+pad(N-L-R)
    assert len(G)==N
    st,desc,out=native(G)
    assert out=='01'+''.join(map(str,x))+str(int(all(x)))
    actual[x]=(st,desc)
assert len({st[:-1] for st,_ in actual.values()})==1
badst,baddesc=actual[(1,1,1)];bad=badst[-1]
good={st[-1] for x,(st,desc) in actual.items() if x!=(1,1,1)}
gooddesc={desc for x,(st,desc) in actual.items() if x!=(1,1,1)}
assert len(gooddesc)==1 and baddesc[0]==next(iter(gooddesc))[0]+1 and len(good)==7
def basis(vs):
    B={}
    for x in vs:
        while x:
            p=x.bit_length()-1
            if p in B:x^=B[p]
            else:B[p]=x;break
    return tuple(B[p] for p in sorted(B,reverse=True))
def rem(B,x):
    for v in B:
        if x&(1<<(v.bit_length()-1)):x^=v
    return x
def member(A,x):return rem(A[1],A[0]^x)==0
def intersection(A,B):
    D={};K=[]
    for a in A:
        u=rem(B,a);v=a
        while u:
            k=u.bit_length()-1
            if k in D:u^=D[k][0];v^=D[k][1]
            else:D[k]=(u,v);break
        if not u:K.append(v)
    return basis(K)
def affine_hull(pieces):
    a=pieces[0][0]
    return a,basis([x^a for x,_ in pieces]+[b for _,B in pieces for b in B])
def combinations_xor(B):
    for xs in product((0,1),repeat=len(B)):
        yield reduce(xor,(b for b,c in zip(B,xs) if c),0)
flat=(bad,basis(g^bad for g in good));assert len(flat[1])==3
assert {bad^x for x in combinations_xor(flat[1])}==good|{bad}
# Hyperplane cover lower bound, exact search on rank3 quotient, every hole pattern.
hyper=[{u for u in range(1,8) if (u&l).bit_count()&1} for l in range(1,8)]
for mask in range(1,128):
    G={i+1 for i in range(7) if mask>>i&1};f=7-len(G)
    best=next(b for b in range(1,4) if any(G<=set().union(*(hyper[i] for i in ix)) for ix in combinations(range(7),b)))
    assert best>=3-(f+1).bit_length()+1
    if f==0:assert best==3
# Real safe 2-flat (first tag 0) and three nonparallel lines through its origin.
safe=[st[-1] for x,(st,desc) in actual.items() if x[0]==0]
a=safe[0];D=basis(x^a for x in safe);assert len(D)==2
lines=[(a,(D[0],)),(a,(D[1],)),(a,(D[0]^D[1],))]
def quotient_cover(pieces,cap):
    h=affine_hull(pieces);W=pieces[0][1]
    for _,B in pieces[1:]:W=intersection(W,B)
    Q=basis(rem(W,v) for v in h[1]);delta=len(Q)
    if delta>cap:return None,delta
    projected=[(rem(W,a^h[0]),basis(rem(W,v) for v in B)) for a,B in pieces]
    good=all(any(member(A,u) for A in projected) for u in combinations_xor(Q))
    return good,delta
assert quotient_cover(lines,2)==(True,2)
assert quotient_cover(lines[:2],2)==(False,2)
assert not any(B==C for (_,B),(_,C) in combinations(lines,2))
# Synthetic large common-direction lift: quotient stays 2, hull rank 52.
common=tuple(1<<i for i in range(30,80))
lift=[(a,basis((*D, *common))) for a,D in lines]
assert len(affine_hull(lift)[1])==52 and quotient_cover(lift,2)==(True,2)
assert quotient_cover(lift[:2],2)==(False,2)
print('actual punctured tape flat:',len(actual),'positive width1200 native histories; common good duration',next(iter(gooddesc))[0],'bad duration',baddesc[0],'; rank3 needs 3 pieces, all genuine hole patterns checked; exact quotient merge rank52/delta2')
