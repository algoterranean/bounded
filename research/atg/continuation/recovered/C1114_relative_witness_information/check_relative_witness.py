from itertools import product, combinations
from math import comb, ceil, log
from random import Random
rng=Random(1114)
# Exact single-gate pointwise error; p^ell linear tests over F_p.
or_checks=0
for p in (2,3,5):
    for n in (1,2,3):
        for ell in (1,2):
            seeds=list(product(range(p),repeat=n*ell))
            for x in product((0,1),repeat=n):
                fail=0
                for a in seeds:
                    y=any(sum(a[t*n+i]*x[i] for i in range(n))%p != 0 for t in range(ell))
                    fail+=(y!=any(x))
                assert fail==(p**((n-1)*ell) if any(x) else 0)
                or_checks+=1
# Exact incidence controls with arbitrary chosen success subsets.
incidence=0
for n in range(1,6):
    for s in range(1,5):
        for _ in range(100):
            mat=[rng.sample(range(s),rng.randrange((s+1)//2,s+1)) for i in range(n)]
            for m in range(1,1<<n):
                I=[i for i in range(n) if (m>>i)&1]
                assert max(sum(j in mat[i] for i in I) for j in range(s))*2>=len(I)
                incidence+=1

def prefix(x,q,c=0):
    r=[c]
    for a in x: r.append((r[-1]+a)%q)
    return r
def encode(x,L,q):
    table={w:prefix(w,q) for w in product((0,1),repeat=L)}
    N=len(x); m=N//L
    rows=[table[tuple(x[j*L:(j+1)*L])+(0,)*max(0,L-(N-j*L))] for j in range(m+1)]
    return rows
prefix_checks=bad_checks=sat_checks=0
for q in (2,3,5):
    for n in range(0,11):
        for x in product((0,1),repeat=n):
            y=prefix(x,q)
            for L in range(1,6):
                m=n//L; rows=encode(x,L,q)
                h=[y[j*L] for j in range(m+1)]
                def good(g):
                    return g[0]==0 and all(g[j+1]==(g[j]+rows[j][L])%q for j in range(m))
                assert good(h)
                got=[(h[i//L]+rows[i//L][i%L])%q for i in range(n+1)]
                assert got==y
                for j in range(len(h)):
                    g=h.copy(); g[j]=(g[j]+1)%q
                    assert not good(g)
                    bad_checks+=1
                prefix_checks+=1
            if q==2 and n<=7:
                for r in product((0,1),repeat=n+1):
                    cnf=(not r[0]) and all(((a or b) and ((not a) or (not b))) if v else (((not a) or b) and (a or (not b))) for v,a,b in zip(x,r,r[1:]))
                    assert cnf==(list(r)==y)
                    sat_checks+=1
# exact binomial bound for selected large block lengths used in proof
binom_checks=0
for d in range(0,25):
    L=64*(d+1)**2
    # coefficient recurrence exact, avoiding recomputing binomials.
    total=term=1
    for j in range(1,(L+d)//2+1):
        term=term*(L-j+1)//j
        total+=term
    assert 4*total<=3*(1<<L)
    binom_checks+=1
print(f"PASS: {or_checks} pointwise random-gate counts; {incidence} relative-seed subset checks; {prefix_checks} table reconstructions; {bad_checks} wrong boundary rejects; {sat_checks} exact path-2CNF assignments; {binom_checks} binomial block bounds.")
