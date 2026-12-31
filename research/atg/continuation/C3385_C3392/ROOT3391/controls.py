from pathlib import Path
import sys,random
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
import native_wrapper1130 as N
rng=random.Random(3391)
chains=0
# Pure schedule arithmetic: labels nonuniform in a bounded-ratio chain.
for r in range(1,8):
    for A in (2,7,13,29):
        H=4*A+100;K=H*3
        for m in (8,24,128,640):
            L=[H*m+rng.randrange(H)]
            for j in range(1,r):
                L.append(L[-1]*rng.randrange(H,K+1))
            assert L[0]//H==m
            for j,l in enumerate(L):
                T=A*(m if j==0 else L[j-1])
                slack=sum(x.bit_length() for x in L)+m.bit_length()+32
                assert T+slack<=l and l<=K**j*L[0]
                chains+=1
print('finite nonuniform chain schedule checks',chains)
# Exact actual raw Val checking. Arbitrary witness returns need not coincide.
repeat=0; val=0
for w in range(1,5):
    for j in range(32):
        raw=N.encode_formula([[(w-1,bool(j%2))]]+
            [[(rng.randrange(w),bool(rng.randrange(2))) for _ in range(1+j%3)] for _ in range(j%4)])
        allw=list(product((0,1),repeat=w)); good=[b for b in allw if N.raw_verify(raw,b)]
        a=good[0] if good else allw[0]
        b=good[-1] if good else allw[-1]
        assert N.raw_verify(raw,a)==N.raw_verify(raw,b)==bool(good)
        for x in allw:
            if not good: assert not N.raw_verify(raw,x)
            val+=1
        repeat+=1
print('actual repeated raw sign/independent witnesses',repeat,'candidate validation',val)
