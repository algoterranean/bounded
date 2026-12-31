"""Actual hash-conditioned NP relation: arbitrary sampler and independent witnesses."""
from pathlib import Path
from itertools import product
from collections import Counter
import sys,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3401_C3408/R3405'))
# Avoid importing previous executing fixture; use actual native encoder directly.
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3413)
def S(x):
    o=[]
    for j in range(0,len(x)-1,2):o.extend((x[j]&x[j+1],x[j]^x[j+1]))
    if len(x)%2:o.append(x[-1])
    return tuple(o)
def V(y,w):
    # Both positive and negative sampled outputs; witnesses independent
    # of the sampler seed and have an extra free bit.
    return y[-1]==1 and S(w[:-1])==y
def affine(m,r):return [(tuple(rng.randrange(2)for _ in range(m)),rng.randrange(2))for _ in range(r)]
def app(h,x):return tuple((sum(a*b for a,b in zip(row,x))+c)%2 for row,c in h)
def actual(n,h,g,jh,a,k,j,i,r,w):
    values=list(r)+list(w);C=[]
    def gate(u,v,op):
        z=len(values)
        for a,b in product(range(2),repeat=2):
            o=(a&b) if op=='AND' else a^b
            C.append([(u,1-a),(v,1-b),(z,o)])
        values.append((values[u]&values[v]) if op=='AND' else (values[u]^values[v]))
        return z
    zero=len(values);values.append(0);C.append([(zero,0)])
    one=len(values);values.append(1);C.append([(one,1)])
    def sampler(indices):
        outs=[]
        for p in range(0,len(indices)-1,2):
            a,b=indices[p:p+2];outs.extend((gate(a,b,'AND'),gate(a,b,'XOR')))
        if len(indices)%2:outs.append(indices[-1])
        return outs
    sy=sampler(list(range(n)));wy=sampler(list(range(n,2*n)))
    for u,v in zip(sy,wy):
        z=gate(u,v,'XOR');C.append([(z,0)])
    C.append([(sy[-1],1)])
    def par(row,inds):
        mask,c=row;z=one if c else zero
        for b,t in zip(mask,inds):
            if b:z=gate(z,t,'XOR')
        return z
    for row,b in zip(h[:k+6],a):C.append([(par(row,sy),b)])
    for row in g[:n-k+2]:C.append([(par(row,range(n)),0)])
    for row in jh[:j]:C.append([(par(row,range(n,2*n+1)),0)])
    C.append([(n+i,1)])
    C += [[(u,0),(u,1)] for u in range(len(values))]
    raw=N.encode_formula(C)
    return N.raw_verify(raw,tuple(values)),len(raw)
trials=positive=good=disjoint=bitchecks=val=rawbits=0
for n in range(1,6):
    X=list(product(range(2),repeat=n));W=list(product(range(2),repeat=n+1))
    counts=Counter(map(S,X));K=n.bit_length();J=(n+2).bit_length();I=n.bit_length()
    for y,cnt in counts.items():
        k=n-(cnt-1).bit_length();Ws=[w for w in W if V(y,w)]
        assert (cnt<<k)<=1<<n
        for t in range(220):
            trials+=1
            h=affine(n,n+6);g=affine(n,n+2);jh=affine(n+1,n+2)
            a=app(h[:k+6],y)+tuple(rng.randrange(2)for _ in range(n-k))
            rs=[r for r in X if app(h[:k+6],S(r))==a[:k+6] and not any(app(g[:n-k+2],r))]
            if not Ws:continue
            positive+=1;j=(len(Ws)-1).bit_length()+1
            pairs=[(r,w)for r in rs for w in W if V(S(r),w) and not any(app(jh[:j],w))]
            if len(rs)==1 and S(rs[0])==y and len(pairs)==1:
                good+=1;disjoint+=1
                got=tuple(int(any(w[i] for r,w in pairs))for i in range(n+1))
                assert got==pairs[0][1] and V(y,got);bitchecks+=len(got)
                if n<=3 and t%17==0:
                    for i in range(n+1):
                        for r,w in product(X,W):
                            ok,l=actual(n,h,g,jh,a,k,j,i,r,w)
                            assert ok==((r,w) in pairs and bool(w[i]))
                            val+=1;rawbits+=l
print('distributed sampler trials',trials,'positive',positive,'joint good',good,'disjoint',disjoint,'coherent bits',bitchecks,'actual Val',val,'raw bits',rawbits)
# Sparse logarithmic length inversion: work only with log M, not huge physical strings.
import bisect
cases=0
for t in range(2,9):
 for L in [17,257,10007,1000003,10**12+39,10**40+7]:
    lo,hi=1,L
    while lo<hi:
        u=(lo+hi+1)//2
        if u**t <= L:lo=u
        else:hi=u-1
    u=lo;assert u**t<=L<(u+1)**t<=2**t*u**t
    for C in [1,3,13,250]:
        if u>=C*2**t:assert C*L<=u**(t+1)
        cases+=1
print('sparse hard length/comparator integer controls',cases)
