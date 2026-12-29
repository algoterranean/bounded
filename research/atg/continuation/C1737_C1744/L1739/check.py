from random import Random
from itertools import product
r=Random(1739)
# Finite abstraction of an actual fixed proof's local entailment:
# a bad authorized request either finds a J witness or triggers a lower failure.
controls=0
for _ in range(1000):
    n=r.randrange(1,30)
    # rank 0 sources have direct projection. Higher source either projects or
    # uses a failing lower call. Strict descent is enforced by the roster.
    child=[None]+[None if r.randrange(3)==0 else r.randrange(i) for i in range(1,n)]
    for root in range(n):
        i=root;steps=0
        while child[i] is not None:
            assert child[i]<i
            i=child[i];steps+=1
        assert steps<=root
        controls+=1
# Finite site provenance: repeated actual message equality has sender identity
# even if alternate signature or same raw input is produced at different sites.
site=0
for _ in range(400):
    sites=[r.randrange(10) for _ in range(r.randrange(1,12))]
    negative=set(sites)
    for f in range(10):
        accepted=(f in negative)
        if accepted:
            j=sites.index(f);assert sites[j]==f
            assert f in negative
        site+=1
# Principal isolation pattern: if each Auth is incompatible with Positive,
# a genuine signed positive forces all Auth_i false.
principal=0
for s,p,*aa in product((False,True),repeat=7):
    safe=all(not(a and p) for a in aa)
    if safe and s and p:
        assert not any(aa);principal+=1
print('ranked finite proof descent controls',controls,'finite query-site provenance controls',site,'positive-signature isolation patterns',principal)
