"""Finite rank-cache invariant controls, not a cryptographic model proof."""
from itertools import product
import random
def val(s):
    v=0
    for a in s: v=3*v+a
    return v
states=0
for q in range(1,9):
    for s in product(range(3),repeat=q):
        assert val(s)<3**q
        for i,a in enumerate(s):
            if a<2:
                t=s[:i]+(a+1,)+(0,)*(q-i-1)
                assert val(t)>val(s)
                states+=1
rng=random.Random(1807)
runs=1000
updates=0
erased=0
rank_inserts=0
for _ in range(runs):
    # keys declared only to the simulated oracle, not the cache teacher
    q=rng.randrange(1,9)
    universe=sorted(rng.sample(range(1,60),q))
    cache={}
    prev=0
    while True:
        # arbitrary adaptive insertion/promotion choices after current prefix
        choices=[k for k in universe if cache.get(k,0)<2]
        if not choices:break
        k=rng.choice(choices)
        old=cache.get(k,0)
        if old==0 and any(j>k for j in cache): rank_inserts+=1
        erased+=sum(j>k for j in cache)
        cache={j:a for j,a in cache.items() if j<k}
        cache[k]=old+1
        v=val(tuple(cache.get(j,0) for j in universe))
        assert v>prev
        prev=v;updates+=1
# exact maximum decoder recovery for a surviving newly inserted short raw key
tests=0
for L in range(2,7):
    for m in range(0,L):
        N,M=1<<L,1<<m
        for a,b,c in product(range(4),repeat=3):
            cover={(a*u*u+b*u+c)%N for u in range(M)}
            assert len(cover)<=M
            tests+=1
print(f'{states} lex update controls; {runs} adaptive runs, {updates} updates, {erased} suffix erasures, {rank_inserts} late smaller-key inserts; {tests} decoder covers')
# Coarse exponent buckets, monotone within-bucket total digit sum
# and reset only larger buckets. Counts polynomial in Q for fixed J.
bucket_cases=0
for Q in range(1,7):
    base=2*Q+1
    for J in range(1,5):
        for vals in product(range(base),repeat=J):
            v=sum(a*base**(J-i-1) for i,a in enumerate(vals))
            for j,a in enumerate(vals):
                if a==2*Q: continue
                t=vals[:j]+(a+1,)+(0,)*(J-j-1)
                vt=sum(x*base**(J-i-1) for i,x in enumerate(t))
                assert v<vt<base**J
                bucket_cases+=1
width_cases=0
for c,w,b,j in product(range(0,6),range(1,4),range(2,13),range(1,9)):
    if b>c+2*w:
        assert b*j>c+w*(j+1)
        width_cases+=1
print(f'{bucket_cases} bucket updates; {width_cases} source growth exponent margins passed')
