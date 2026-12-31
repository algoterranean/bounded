from dual import *
from itertools import product
rng=Random(3279)
# Genuine positive native SAT base CP, exact historical guard and verifier.
raw=N.encode_formula([])
p=Plan(raw,1,1);sigma=p.eval(())
T=A.base(raw,1,1);w=A.U.lift(raw,(),T[:6])
assert A.U.guard(T[5],1) and A.U.verify(T[5],w,1)
terms=reference_base(p,sigma)
assert terms==P.unpack(A.W.unmark(w),(p.n,)*3)
cols=[pair(b,c)for a,b,c in terms];D=duals(cols)
nchecks=0
for i,d in enumerate(D):
    for j,b in enumerate(cols):
        assert dot(d,b)==int(i==j);nchecks+=1
for j in (2,7,31):
    for _ in range(100):
        ii=[rng.randrange(p.k)for i in range(j)]
        jj=ii.copy()
        if _%2:jj[-1]=(jj[-1]+1)%p.k
        assert product_dot(D,cols,ii,jj)==int(ii==jj)
print('actual native base',p.n,p.k,'full dual identities',nchecks,'symbolic power pair comparisons',300)
# Actual small ST core with literal fixed derivative and exact rank-two
# blocks. Materialize power and all CPs, mutate only a first-leg bit.
R=A.ST.compile_system([('const',0,0,None)])
a,b,c=R.dim
T0=R.T
factors=P.unpack(R.witness({0:0},A.mul2),R.dim)
assert P.check(T0,R.dim,factors,A.mul2)
basecols=[pair(y,z) for x,y,z in factors];baseD=duals(basecols)
# Explicit 2-copy tensor as actual three-mode grouped products.
terms2=A.power_terms(factors,2,A.mul2);a2,b2,c2=(a*a,b*b,c*c)
def powersmall(T,dim):
    a,b,c=dim; d=(a*a,b*b,c*c);arr=bytearray(d[0]*d[1]*d[2])
    for i,j,k,v in P.nz(T,dim):
        for ii,jj,kk,w in P.nz(T,dim):
            arr[((i*a+ii)*d[1]+j*b+jj)*d[2]+k*c+kk]=v&w
    return bytes(arr)
X=powersmall(T0,R.dim);assert P.check(X,(a2,b2,c2),terms2,A.mul2)
cols2=[pair(y,z)for x,y,z in terms2];D2=duals(cols2)
for i in range(len(terms2)):
    for j in range(len(terms2)):
        assert dot(D2[i],cols2[j])==int(i==j)
# Actual dual contraction against an entire corrupted coefficient row,
# using materialized CP residual, not an abstract equality oracle.
for _ in range(15):
    target=rng.randrange(len(terms2));xcoord=rng.randrange(a2)
    src=list(terms2);x,y,z=src[target];xx=list(x);xx[xcoord]^=1
    src[target]=(tuple(xx),y,z)
    assert not P.check(X,(a2,b2,c2),src,A.mul2)
    residual=0
    for i,(xx,yy,zz) in enumerate(src):
        if xx[xcoord] ^ terms2[i][0][xcoord]:residual^=pair(yy,zz)
    assert all(dot(d,residual)==int(i==target)for i,d in enumerate(D2))
# Dependency rejected.
try:duals([1,1]);raise AssertionError
except ValueError:pass
plan=Plan(raw,7,1);s=plan.eval(())
orig=lambda t,x:plan.bit(t*3*plan.N+x,s)
assert not discrepancy(plan,s,orig,0,0)
bad=lambda t,x:orig(t,x)^int(t==0 and x==plan.N-1)
assert discrepancy(plan,s,bad,0,plan.N-1)
assert not discrepancy(plan,s,bad,0,0)
assert not discrepancy(plan,s,bad,plan.K,0)
print('actual small power',R.dim,(a2,b2,c2),len(terms2),'full dual identities',len(terms2)**2,'mutated actual CP contractions',15,'dependent reject and symbolic mismatch',4)
