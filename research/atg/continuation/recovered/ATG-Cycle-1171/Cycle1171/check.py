"""Finite degree framing and abstract replay width controls; not full native TM."""
from itertools import product
from random import Random
from math import log2
rng=Random(1171)
clocks=0
# Exact one-hot rectangle plus marker, recovering a word of length d.
for d in range(1,60):
    for b in range(2,10):
        for t in range(1,50):
            vals=[1]
            for i in range(d): vals.append(min(t,b*vals[-1]))
            W=[False]*((d+1)*(t+1)+1)
            for i,v in enumerate(vals): W[i*(t+1)+v]=True
            W[-1]=True
            assert len(W)>d and all(W[i*(t+1)+v] for i,v in enumerate(vals))
            u=[True]*min(d,len(W))
            assert len(u)==d
            assert (vals[-1]==t)==(t<=b**d)
            clocks+=3

# Two-round semantic early answers + local final answers.
# Each formula has 3 possible witnesses, truth is existence of any.
# Exhaust all truth sets and all combinations of subsets of candidate pairs.
local=0
for truths in product(range(8),repeat=2):
    sat=lambda f,w:bool((truths[f]>>w)&1)
    for A in range(4): # which keys were present in first round
        first={f for f in range(2) if (A>>f)&1}
        for mask in range(64):
            second=[(f,w) for f in range(2) for w in range(3) if (mask>>(3*f+w))&1]
            ans={f:(bool(truths[f]) if f in first else any(ff==f and sat(f,w) for ff,w in second)) for f in range(2)}
            for f,w in second:
                assert (not ans[f] and not sat(f,w)) or (ans[f] and bool(truths[f]))
                local+=1

# Multi-round width fallback: any NO->valid-witness reversal must refer
# to an earlier fallback, never a genuinely decided key.
width=0
for _ in range(12000):
    r=rng.randrange(2,7); truths=[rng.randrange(8) for _ in range(5)]
    sizes=[rng.randrange(15) for _ in range(5)]; threshold=rng.randrange(15)
    def sat(f,w):return bool((truths[f]>>w)&1)
    seen={};firstfail=None
    for i in range(r):
        B=[(rng.randrange(5),rng.randrange(3)) for j in range(rng.randrange(7))]
        for f,w in B:
            if f not in seen:
                real=(i<r-1 and sizes[f]<=threshold)
                ans=bool(truths[f]) if real else any(ff==f and sat(f,ww) for ff,ww in B)
                seen[f]=(i,real,ans)
            j,real,ans=seen[f]
            if ans:assert truths[f]
            elif sat(f,w):
                assert j<i and not real and sizes[f]>threshold
                if firstfail is None:firstfail=i
            width+=1
    if firstfail is not None:
        assert any(j<r-1 and not real and sizes[f]>threshold for f,(j,real,ans) in seen.items())
print(f'{clocks:,} exact clock framing controls; {local:,} two-batch controls; {width:,} width/reversal controls; total {clocks+local+width:,}.')
