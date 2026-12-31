from paid_power import *
from random import Random
rng=Random(3271)
tests=0
for j in (1,2,3,5,9,17,33,65):
    for d in range(1,26):
        b=d+rng.randrange(1,30);s=P.safe_scalar(b,d,j)
        n=s+b-d;k=s+b
        assert amplified_gap(n,k,s,j)>0
        if j>=1:
            assert 2*s**(j-1)>=n**(j-1)
        tests+=1
# Real ST slice data (not a symbolic rank oracle). Small systems, exhaustive
# rationally paid test of the decision kernel, no huge power allocation.
for eqs,want in [
    ([('const',0,0,None)],True),
    ([('const',0,1,None)],True),
    ([('const',0,0,None),('const',0,1,None)],False),
    ([('add',2,0,1),('const',2,0,None)],True),
]:
    R=P.ST.compile_system(eqs);a,b,c=R.dim
    assert a==b
    A=[tuple(sum(int(R.T[(i*a+j)*c+h])<<j for j in range(a)) for i in range(a)) for h in range(c)]
    assert all(rank(B)==1 for B in A[:-1])
    assert rank([flatten(B,a) for B in A[:-1]])==c-1
    got,mask=affine_decide(A,a//3)
    assert got==want,(eqs,got,want)
    print('actual affine ST',R.dim,'derivatives',c-1,'decision',got)
assert not decide((),10**100)
print('paid gap controls',tests,'affine ST 4','huge degree reject 1')
raw=P.N.encode_formula([])
d=P.base(raw,1,1)
n=d[4].d[0];k=len(d[4].terms);m=d[2].dim[0]//3;c=d[2].dim[2]
assert structural(d[4].T,n,m,c) is not None
assert P.U.guard(d[5],1)
print('actual native guarded base before payment restriction',n,k,m,c)
