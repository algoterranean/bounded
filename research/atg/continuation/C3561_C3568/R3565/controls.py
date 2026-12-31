"""Actual cap/log inequalities + tiny raw-valuation noninterference.
No infinite oracle or PH circuit lower bound simulated."""
from pathlib import Path
from itertools import product
from math import isqrt
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
# All physically accessible descriptor lengths for exact square padding
# at unary test lengths n=2^r. Work on integer log lengths.
cases=desc=near=0
for r in (8,16,32,64,128,256,512,1024):
    for c in (1,2,3,5,7):
        assert c<r
        for pad in (4,7,10):
            mmax=isqrt(r*c)-pad
            for m in range(max(0,mmax+1)):
                assert (m+pad)**2<=r*c and m<r
                cap=1<<m;fresh=1<<r
                assert cap<fresh
                # all nested lengths monotonically decrease from a
                # physically charged first subquery cap
                for child in (0,cap//2,cap):
                    for b in (0,child//2,child):
                        assert b<=child<=cap<fresh;desc+=1
                cases+=1
            if mmax>=0:
                assert (mmax+1+pad)**2>r*c;near+=1
print('exact square-padding accessible descriptors',cases,
      'nested base-length inequalities',desc,'next descriptor rejected',near)
# Tiny actual raw Val check, two oracle worlds agree on short bits but
# differ on all fresh block coordinates. The bounded verifier may query
# only shorter addresses; its actual one-variable CNF/witness unchanged.
fresh=4;cap=2
short=[tuple(x) for k in range(cap+1)for x in product((0,1),repeat=k)]
freshkeys=list(product((0,1),repeat=fresh))
rawchecks=worlds=0
for vals in product((0,1),repeat=len(short)):
    R0=dict(zip(short,vals));R0.update(dict.fromkeys(freshkeys,0))
    R1=dict(zip(short,vals));R1.update(dict.fromkeys(freshkeys,1))
    def output(R):
        sign=sum(R[x] for x in short)%2
        F=tuple(N.encode_formula([[(0,bool(sign))]]))
        ws=tuple(w for w in ((0,),(1,))if N.raw_verify(F,w))
        return F,ws
    F0,w0=output(R0);F1,w1=output(R1)
    assert F0==F1 and w0==w1 and len(w0)==1
    rawchecks+=4;worlds+=2
print('toy bounded raw verifier worlds',worlds,'actual historical Val checks',rawchecks,
      'fresh block flipped',len(freshkeys))
