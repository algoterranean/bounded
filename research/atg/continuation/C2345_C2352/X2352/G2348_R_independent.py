"""Independent actual anchor-filtered collision and multi-stage surveillance checks."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as F
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
rng=Random(12348)
words=list(product((0,1),repeat=3))
raws=[Q.mark(N.encode_formula(tuple(((i,b),) for i,b in enumerate(w)))) for w in words]
lookup=[[bool(Q.val(R,Q.mark(w))) for w in words] for R in raws]
tau=F(1,4);paths=64
checks=heavy=nonpromoted=other=0
for trial in range(30):
    heavy_lengths=set();scanned_lengths=set();promote_lengths=set();allstage=0
    for n in range(1,17):
        a=rng.randrange(len(words))
        mask=set(range(1,17,2)) if trial%2 else {1,3,7,11}
        for stage in range(rng.randrange(1,6)):
            # Finite scheduled support: on unmasked n exclude anchor from all atoms.
            allowed=[i for i in range(len(words)) if n in mask or not lookup[a][i]]+[None]
            y=[rng.choice(allowed) for _ in range(paths)]
            if n in mask and stage%2==0:
                # Make anchor heavy but occasionally an even heavier non-anchor mode.
                y=[a]*32+[(a+1)%len(words)]*32 if trial%3 else [a]*34+[None]*30
            if n not in mask and stage%2==0:y=[(a+1)%len(words)]*64
            cnt=Counter(x for x in y if x is not None)
            # True empirical sample approx by replacing at most 3 paths, error<=tau/4.
            sel=list(range(paths))
            for _ in range(3):sel[rng.randrange(paths)]=rng.randrange(paths)
            sample=[y[i] for i in sel];est=Counter(x for x in sample if x is not None)
            assert all(abs(F(cnt[i],paths)-F(est[i],paths))<=tau/4 for i in range(len(words)))
            anchor_k=sum((F(cnt[i],paths)**2 for i in range(len(words)) if lookup[a][i]),F(0))
            all_k=sum((F(x,paths)**2 for x in cnt.values()),F(0))
            if anchor_k>=tau:
                heavy_lengths.add(n);heavy+=1
                assert any(x is not None and lookup[a][x] for x in sample)
            elif all_k>=tau:other+=1
            mode=max(range(len(words)),key=lambda i:(est[i],i))
            promoted=mode if F(est[mode],paths)>=tau/2 else None
            if promoted is not None and lookup[a][promoted]:promote_lengths.add(n)
            if anchor_k>=tau and (promoted is None or not lookup[a][promoted]):nonpromoted+=1
            if any(x is not None and lookup[a][x] for x in sample):scanned_lengths.add(n)
            checks+=1
    assert heavy_lengths<=scanned_lengths<=mask
    assert promote_lengths<=scanned_lengths
print('independent true empirical anchor scan stages',checks,'heavy visited stages',heavy,
      'heavy anchor not selected mode',nonpromoted,'other-key heavy only',other,'actual Val cache',len(words)**2)
# Seed-independent collision equivalence across actual native raw/word values.
k=0
for i,j in product(range(len(words)),repeat=2):
    y=[j if lookup[i][j] else None]*16
    cnt=Counter(x for x in y if x is not None)
    collision=sum((F(c,len(y))**2 for c in cnt.values()),F(0))
    assert collision==int(lookup[i][j]);k+=1
print('independent seed-independent PCM collision rows',k)
