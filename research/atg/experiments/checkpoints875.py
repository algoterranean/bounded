#!/usr/bin/env python3
"""Exact ordinal checkpoint program and finite-field aggregate controls."""
from itertools import product
import random
rng=random.Random(875)
nwords=nagg=0
for r in range(0,10):
    words=[(ell,tuple(p)) for ell in range(r+1) for p in product((0,1),repeat=ell)]
    assert len(words)==2**(r+1)-1
    for j,(ell,p) in enumerate(words):
        e=(j+1).bit_length()-1;v=j-(2**e-1)
        got=tuple((v>>(e-i-1))&1 for i in range(e))
        assert e==ell and got==p;nwords+=1
    for prime in (2,3,5,7):
        for _ in range(10):
            terms=[(rng.randrange(prime),tuple(rng.randrange(r) for _ in range(rng.randrange(5))) if r else ())
                   for _ in range(8)]
            def coeff(c,ell):return (c*(ell+1)+ell*ell)%prime
            exact=0
            for ell,p in words:
                padded=p+(0,)*(r-ell)
                exact+=sum(coeff(c,ell)*int(all(padded[i] for i in inds)) for c,inds in terms)
            calc=0
            for ell in range(r+1):
                for c,inds in terms:
                    if all(i<ell for i in inds):
                        calc+=coeff(c,ell)*pow(2,ell-len(set(inds)),prime)
            assert exact%prime==calc%prime;nagg+=1
print('E875',nwords,'ordinal program snapshots',nagg,'finite-field checkpoint aggregates PASS')
