from itertools import product
from random import Random
rng = Random(237)
# A path of three overlapping bags: two occurrences of each shared variable
bags = [(0,1), (1,2), (2,3)]
for K in (2,3,4):
    choices = list(range(K))
    for _ in range(1000):
        allowed = [{t for t in product(choices, repeat=2) if rng.randrange(2)}
                   for _ in bags]
        down = [None]*3
        down[-1] = allowed[-1]
        for i in (1,0):
            down[i] = {t for t in allowed[i] if any(t[1]==u[0] for u in down[i+1])}
        all_policies = [p for p in product(choices, repeat=4)
                        if all(tuple(p[j] for j in bag) in a for bag,a in zip(bags,allowed))]
        assert bool(down[0]) == bool(all_policies)
        if down[0]:
            a = next(iter(down[0]))
            b = next(t for t in down[1] if t[0]==a[1])
            c = next(t for t in down[2] if t[0]==b[1])
            assert a+b[1:]+c[1:] in all_policies
# Arbitrary binary interactions; exact implication-path conflict criterion.
for _ in range(1000):
    n=5
    clauses=[(rng.randrange(2*n),rng.randrange(2*n)) for __ in range(rng.randrange(21))]
    adj=[{i} for i in range(2*n)]
    for a,b in clauses:
        adj[a^1].add(b); adj[b^1].add(a)
    for k in range(2*n):
        for i in range(2*n):
            if k in adj[i]: adj[i] |= adj[k]
    impossible=any((2*i+1 in adj[2*i]) and (2*i in adj[2*i+1]) for i in range(n))
    sat=any(all((p[a//2]==(a%2)) or (p[b//2]==(b%2)) for a,b in clauses)
            for p in product((0,1),repeat=n))
    assert impossible == (not sat)
print("A237: 3000 join-tree controls; 1000 arbitrary binary interaction controls")
