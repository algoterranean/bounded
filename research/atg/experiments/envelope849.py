#!/usr/bin/env python3
"""Finite actual native verifier controls of affine seed enumeration."""
from itertools import product
from pathlib import Path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V
rng=random.Random(849); cases=checks=0
for _ in range(260):
    inds=sorted(rng.sample(range(1,20),rng.randrange(1,7)))
    vals=[rng.randrange(2) for _ in inds]
    F=cnf([[j if v else -j] for j,v in zip(inds,vals)])
    _,width=parse(F)
    r=rng.randrange(1,len(inds)+1)
    basis=[[rng.randrange(2) for _ in inds] for _ in range(r)]
    seed=[rng.randrange(2) for _ in basis]
    offset=[v ^ (sum(b[i]*s for b,s in zip(basis,seed))%2) for i,v in enumerate(vals)]
    found=False
    for z in product((0,1),repeat=r):
        bits=[v^(sum(b[i]*s for b,s in zip(basis,z))%2) for i,v in enumerate(offset)]
        dense=['0']*width
        for j,v in zip(inds,bits):dense[j-1]=str(v)
        checks+=1
        if V(F,''.join(dense)):found=True
    assert found
    cases+=1
print(f"envelope849 PASS: {cases} actual positive CNFs; {checks:,} affine seed expansions checked by original dense verifier")
