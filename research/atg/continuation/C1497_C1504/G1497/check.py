from math import gcd
from functools import reduce
from itertools import product
from random import Random
R=Random(1497);c=[0,0,0,0,0]
def vp(d,p):
    v=0
    while d%p==0:d//=p;v+=1
    return v
for n in range(1,5):
    for _ in range(100):
        k=R.randrange(n+1);p=R.choice((2,3,5));m=R.randrange(1,5)
        ds=[R.randrange(1,40) for i in range(k)]
        x=[R.randrange(-6,7) for i in range(n)]
        q=[p**max(0,m-vp(ds[i],p)) if i<k else 1 for i in range(n)]
        # Each feasible functional basis coefficient is q_i times an integer.
        gamma=reduce(gcd,[q[i]*x[i] for i in range(n)],0)
        for a in product(range(-2,3),repeat=n):
            v=sum(a[i]*q[i]*x[i] for i in range(n))
            assert (not gamma and v==0) or (gamma and v%gamma==0)
        # Modular check: selected basis maps satisfy exactly the required divisibility.
        for i in range(k):
            assert ds[i]*q[i]%p**m==0
            assert q[i]==1 or ds[i]*(q[i]//p)%p**m!=0
        # If u belongs to projected lattice, gamma is necessarily divisible.
        if all(x[i]%ds[i]==0 for i in range(k)) and all(x[i]==0 for i in range(k,n)):
            assert gamma%p**m==0
        c[0]+=1
for n in range(1,9):
    for _ in range(300):
        k=3;mod=R.randrange(2,12)
        # Arbitrary exact first-failure labels plus 'pass'.
        labels=[R.randrange(k+1) for i in range(n)]
        lam=[R.randrange(-7,8) for i in range(n)]
        C=max(map(abs,lam));K=labels.count(k)
        if not C:continue
        budget=0
        for j in range(k):
            b=[int(v==j) for v in labels]
            # choose an actual eligible representative that the functional kills mod modulus.
            # zero is always possible; arbitrary nonzero reps found locally, not source asserted.
            l=b.copy()
            for tries in range(10):
                if sum(x*y for x,y in zip(l,lam))%mod==0:break
                i=R.randrange(n);l[i]+=R.choice((-1,1))
            else:l=[0]*n
            if sum(x*y for x,y in zip(l,lam))%mod:l=[0]*n
            assert sum(x*y for x,y in zip(l,lam))%mod==0
            budget+=sum(abs(x-y) for x,y in zip(b,l))
        residue=sum(lam)%mod;dist=min(residue,mod-residue)
        assert C*(K+budget)>=dist
        c[1]+=1
# Odd triangle incidence: no exact cover, but rational span all and integral lattice parity obstruction.
tri=[(1,1,0),(0,1,1),(1,0,1)]
assert not any(tuple(sum(a[i]*tri[i][j] for i in range(3)) for j in range(3))==(1,1,1) for a in product(range(-3,4),repeat=3))
assert tuple(sum(row[j] for row in tri) for j in range(3))==(2,2,2)
c[2]+=1
# Two alternative exact-cover pairs can yield full integer lattice after including a singleton boundary.
# The singleton then supports elimination of all three coordinate generators.
v=(1,0,0);e2=tuple(tri[0][j]-v[j] for j in range(3));e3=tuple(tri[1][j]-e2[j] for j in range(3))
assert (v,e2,e3)==((1,0,0),(0,1,0),(0,0,1));c[2]+=1
# ROOT1487 actual source predicate translation: predecessor unit clauses force y.
for n in range(1,6):
    words=list(product((0,1),repeat=n))
    for y in words:
        prereq=[[(i,y[i])] for i in range(n)]
        for clause in [[],[(0,1-y[0])],[(i,1-y[i]) for i in range(n)]]:
            def sat(cl,x):return any(x[i]==b for i,b in cl)
            first=[x for x in words if all(sat(cl,x) for cl in prereq) and not sat(clause,x)]
            assert first==[y];c[3]+=1
# Fixed matrix coefficient hull: coprime prime powers sum to all Z.
# But rank-one determinants force det(T1+T2) divisible by product.
for m in range(3,8):
    d=2**m*3**m
    for _ in range(100):
        a,b,c1,d1=[R.randrange(-4,5) for i in range(4)]
        e,f,g,h=[R.randrange(-4,5) for i in range(4)]
        M=[[2**m*u*v+3**m*w*z for v,z in ((c1,g),(d1,h))] for u,w in ((a,e),(b,f))]
        det=M[0][0]*M[1][1]-M[0][1]*M[1][0]
        assert det%d==0 and 36%d!=0
        c[4]+=1
print('sector dual profiles, robust mass bounds, incidence controls, actual-prefix predicates, nonlinear rank controls:',*c)
