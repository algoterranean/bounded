"""Finite approximation of common-scale provider and standard first-match phase.
Not an actual NE simulator or a proof of premise."""
import random
rng=random.Random(1542)
cases=0;matches=0
for _ in range(300):
    k=rng.randrange(1,8);n=2**rng.randrange(k+1,k+5)
    # arbitrary phase key coincidences, with fixed actual truth on each key
    keys=[rng.randrange(2*k+1) for s in range(k)]
    truth={f:rng.randrange(2) for f in keys}
    # provider outputs valid witness on every positive matched key; negatives arbitrary
    vals=[(f,1) if truth[f] else (f,rng.randrange(2)) for f in keys]
    def verify(f,w):return truth[f] and w==(f,1)
    for idx,F in enumerate(keys):
        s=next(t for t,x in enumerate(keys) if x==F)
        assert s<=idx
        verdict=verify(F,vals[s]);assert bool(verdict)==bool(truth[F]);matches+=1
    cases+=1
# independent i.o. success sets need not intersect
assert not(set(range(0,100,2))&set(range(1,100,2)))
# simultaneous compact length block coverage for fixed exponents
scales=0
for j in range(2,40):
    ell=100+j
    S=range(ell,j*(ell+1)+1)
    for c in range(1,j):
        L=c*ell+c
        assert L in S;scales+=1
print(cases,"common-scale fixtures;",matches,"first-match correctness controls;",scales,"compact robust coverage controls")
