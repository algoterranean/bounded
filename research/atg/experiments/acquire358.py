#!/usr/bin/env python3
"""Finite checks of R358 combinatorial invariants; no substitute D or native trace."""
import random

def dialogue(supports, t, rng):
    live = set(range(len(supports)))
    words = set()
    calls = 0
    while live:
        j = rng.choice(tuple(sorted(live)))
        assert len(supports[j] & words) <= t
        if len(supports[j]) <= t:
            return True, calls, words
        # Arbitrary allowed batch: may include already accumulated words.
        batch = set(rng.sample(sorted(supports[j]), t+1))
        words |= batch
        live = {i for i in live if len(supports[i] & words) <= t}
        calls += 1
        assert j not in live
        assert all((i in live) == (len(s & words) <= t)
                   for i,s in enumerate(supports))
        assert len(words) <= calls*(t+1) and calls <= len(supports)
    return False, calls, words

def affspace(points):
    if not points:
        return set()
    a = points[0]
    lin = {0}
    for b in points[1:]:
        diff = a^b
        lin |= {x^diff for x in lin}
    return {a^x for x in lin}

def main():
    rng = random.Random(358)
    good = bad = 0
    for _ in range(3000):
        t = rng.randrange(6)
        supports = [set(rng.sample(range(35), rng.randrange(36)))
                    for _ in range(rng.randrange(1,22))]
        result,calls,words = dialogue(supports,t,rng)
        assert result == any(len(s)<=t for s in supports)
        if result:
            good += 1
        else:
            bad += 1
            assert all(len(s&words)>t for s in supports)
    for _ in range(1000):
        m = rng.randrange(2,13)
        d = rng.randrange(min(m,5))
        # Arbitrarily select actual returned vectors outside the current chart.
        points = []
        for i in range(d+2):
            old = affspace(points)
            choices = sorted(set(range(1<<m))-old)
            if not choices:
                break
            points.append(rng.choice(choices))
            assert len(affspace(points)) == 1 << (len(points)-1)
        if len(points) == d+2:
            assert len(affspace(points)) > 1 << d
    print(f'R358: 3000 acquisition controls ({good} sparse targets, {bad} refutations); 1000 rank controls passed.')

if __name__ == '__main__':
    main()
