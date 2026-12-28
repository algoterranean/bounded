from itertools import product
import random
rng=random.Random(1566)
# Finite analogue: a success set for every masked generator, returning
# precisely one positive point when it has positives. Negative masks remain
# valid finite tree nodes. At each phase choose a successful child if positive,
# otherwise retain mask. The menu tries all finite-node finders.
checks=nodes=0
for N,k,repeat in [(3,4,128),(8,5,240),(16,6,160)]:
    for _ in range(repeat):
        universe=set(range(N))
        sat=[{x for x in universe if rng.randrange(2)} for _ in range(k)]
        masks=[universe]
        chosen=universe
        menus=[]
        for s in range(k):
            pairs=[]
            for mask in masks:
                pos=sorted(mask & sat[s])
                hit={rng.choice(pos)} if pos else set()
                pairs.append((mask,hit))
                nodes+=1
            success=set().union(*(h for m,h in pairs))
            menus.append(success)
            old=chosen
            actual_hit=next(h for m,h in pairs if m==old)
            if old & sat[s]:
                assert actual_hit
                chosen=actual_hit
            else:
                assert not actual_hit
            assert chosen
            for i in range(s+1):
                assert (chosen & sat[i]) <= menus[i]
                checks+=1
            masks=[m for a,h in pairs for m in (a,h)]
        assert chosen
print('nested/menu prefix checks',checks,'finite branch nodes',nodes)
# Isolated success sets can be disjoint, but recomputation on masked input
# permits a second finder to hit within selected first mask.
U={0,1}
assert {0}&{1}==set()
assert ({0}&U)=={0}
print('disjoint isolated successes calibration 1')
