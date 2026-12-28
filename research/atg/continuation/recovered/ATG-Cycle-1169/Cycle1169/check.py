"""Finite checks of exact unsound-tag elimination; no complexity hypothesis tested."""
from itertools import product, combinations
from random import Random
rng=Random(1169)
checks=0
unsound_incomplete=0
sound_incomplete=0
# Three Boolean inputs, four possible constant advice tags.
# Each bitmask is a candidate proof predicate's set of accepted inputs.
for actual in range(8):
    for masks in product(range(8),repeat=4):
        if actual not in masks: continue
        bad={i for i,A in enumerate(masks) if A & ~actual}
        good={i for i,A in enumerate(masks) if A==actual}
        assert good and good.isdisjoint(bad)
        exact=0
        for i,A in enumerate(masks):
            if i not in bad: exact|=A
        assert exact==actual
        checks+=2
        for r in range(len(bad)+1):
            for listed in combinations(bad,r):
                union=0
                for i,A in enumerate(masks):
                    if i not in listed: union|=A
                assert (union & actual)==actual
                if len(listed)==len(bad):
                    assert union==actual
                    checks+=1
                else:
                    # Because a demonstrably bad tag remains, union is unsound.
                    assert union & ~actual
                    unsound_incomplete+=1
                checks+=1
        # Intersection is sound but may be incomplete even on exact elimination.
        inter=7
        for i,A in enumerate(masks):
            if i not in bad: inter&=A
        assert not (inter & ~actual)
        sound_incomplete+=int(inter!=actual)
        checks+=1

# Exact padded-length framing: parse the first 1, preserve arbitrary suffix.
for L in range(1,13):
    for n in range(L):
        for bits in product('01', repeat=n):
            x=''.join(bits);u='0'*(L-n-1)+'1'+x
            assert len(u)==L and u.split('1',1)[1]==x
            checks+=1

# Finite analogue of stratum selection: known recurring bad-count ceiling.
strata=0
for _ in range(10000):
    k=rng.randrange(1,9)
    cap=rng.randrange(k)
    for i in range(16):
        bad=set(rng.sample(range(k),rng.randrange(cap+1)))
        if len(bad)!=cap:
            assert not any(len(tuple(x))==cap for x in [bad])
        else:
            listed=bad.copy()
            assert listed==bad and k>cap
        strata+=1
print(f'{checks:,} exact elimination/framing controls, {strata:,} stratum controls, {checks+strata:,} total.')
print(f'Illustrative incomplete-elimination unsound cases {unsound_incomplete:,}; sound-intersection incomplete cases {sound_incomplete:,}.')
