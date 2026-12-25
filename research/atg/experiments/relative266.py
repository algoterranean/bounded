"""Finite control of relative existential-closure scheduling only."""
from random import Random
rng=Random(266)
checks=0
for n in range(2,8):
    for _ in range(500):
        # Nodes are finite feature sets; all features persist in extensions.
        all_nodes={0}|{rng.randrange(1<<n) for _ in range(n*n)}
        forbidden=1<<(n-1)
        current=0
        for j in range(n-1):
            gate=1<<j
            allowed=[v for v in all_nodes if v&current==current and v&gate and not v&forbidden]
            if allowed:
                current=rng.choice(allowed)
        assert not current&forbidden
        for j in range(n-1):
            gate=1<<j
            if not current&gate:
                assert all(v&forbidden for v in all_nodes if v&current==current and v&gate)
            checks+=1
print('L266 finite omission controls',checks)
