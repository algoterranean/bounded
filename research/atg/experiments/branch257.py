"""Finite controls for L257's conjunction/refinement combinatorics only."""
from itertools import combinations
from random import Random
rng = Random(257)
checks = 0
for n in range(2,7):
    subsets = [frozenset(S) for k in range(n+1) for S in combinations(range(n),k)]
    for _ in range(50):
        facets = [rng.choice(subsets) for _ in range(2*n)]
        live = lambda S: any(S <= P for P in facets)
        for C in subsets:
            if not live(C): continue
            refinements = [D for D in subsets if C <= D and live(D)]
            split = [(B0,B1) for B0,B1 in combinations(refinements,2) if not live(B0|B1)]
            maximal = [D for D in refinements if not any(D < E for E in refinements)]
            assert bool(split) == (len(maximal)>1)
            if not split:
                # All finite unions of live refinements lie in the unique facet.
                merged = frozenset().union(*refinements)
                assert live(merged) and merged == maximal[0]
            checks += 1
print('L257 finite context controls', checks)
