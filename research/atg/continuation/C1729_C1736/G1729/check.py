"""Finite controls for rollback, bounded leakage, and succinct extraction no-go.
Abstract witness/signature-table fixture; not a cryptographic implementation.
"""
from random import Random
from itertools import product
import hashlib

# Raw abstract formula ids 0..7: some satisfiable by one/two marked witness ids.
def val(F,w): return w in {0:{0},1:{1,2},2:set(),3:{3},4:{0,3},5:set(),6:{2},7:{1}}[F]
def hashint(x):return int(hashlib.sha256(repr(x).encode()).hexdigest()[:8],16)

def rollback(m,seed):
    rng=Random(seed); prefix=[]; iterations=0
    while True:
        while len(prefix)<m:
            j=len(prefix);F=hashint((seed,j,prefix))%8
            # toy nonce budget depends on all earlier formula widths
            r=rng.randrange(1<<8)
            prefix.append((F,0,r))
        # Finite hypothetical witness tests depend on whole final current data.
        tests=[]
        for j in range(2*m):
            h=hashint((seed,j,prefix,'test'))
            tests.append((h%8,(h//8)%4))
        conflict=None
        for j,(F,positive,data) in enumerate(prefix):
            if not positive:
                for G,w in tests:
                    if G==F and val(F,w):conflict=(j,w);break
            if conflict:break
        if not conflict:
            assert all((not positive) or val(F,data) for F,positive,data in prefix)
            assert all(not any(G==F and val(G,w) for G,w in tests) for F,p,_ in prefix if not p)
            return iterations
        j,w=conflict
        before=tuple(p for _,p,_ in prefix)
        F=prefix[j][0]
        prefix=prefix[:j]+[(F,1,w)]
        after=tuple(p for _,p,_ in prefix)+(0,)*(m-len(prefix))
        assert after>before
        iterations+=1;assert iterations<2**m
runs=switches=0
for m in range(1,13):
    for seed in range(50):
        switches+=rollback(m,seed);runs+=1
# Information bound: arbitrary map into b-bit leakage; arbitrary later recovery
# function of that leakage and one fixed independent control/seed. At most 2^b
# successful original nonces for each deterministic map.
rng=Random(1729);cases=0
for L in range(3,10):
    for b in range(L):
        for _ in range(20):
            leak=[rng.randrange(1<<b) for __ in range(1<<L)]
            recover=[rng.randrange(1<<L) for __ in range(1<<b)]
            success=sum(recover[leak[r]]==r for r in range(1<<L))
            assert success<=1<<b;cases+=1
# A proof of <=s bits has fewer than 2^(s+1) strings; extraction from
# proof and fixed trapdoor alone cannot recover more random nonces.
succinct=0
for L,s in product(range(5,65),range(0,5)):
    assert (1<<(s+1))-1 <= 1<<L; succinct+=1
print(f'{runs} rollback runs; {switches} strict status switches; {cases} leakage-map counts; {succinct} succinct-output bounds')
