"""Finite abstract checks of fixed-code semantic patching (not native D_old)."""
from itertools import product
from random import Random
def simulate(terms, depth, batch_size):
    table = {}
    seen = set()
    patches = 0
    while True:
        prefix = ()
        failure = None
        for stage in range(depth):
            batch = terms(stage, prefix)
            responses = tuple(table.get(key, -1) for key, _ in batch)
            if failure is None:
                for (key, wit), value in zip(batch, responses):
                    if value == -1 and wit == key % 2:
                        failure = (key, wit)
                        break
            prefix += (responses,)
        assert prefix not in seen
        seen.add(prefix)
        if failure is None:
            assert patches <= (batch_size + 1)**depth
            return patches
        key, witness = failure
        assert key not in table and witness == key % 2
        table[key] = witness
        patches += 1
count = 0
worst = 0
pairs = list(product(range(2),range(2)))
for choices in product(pairs, repeat=4):
    def terms(stage, prefix):
        if stage == 0:
            return (choices[0],)
        return (choices[1+prefix[0][0]+1],)
    n = simulate(terms, 2, 1)
    count += 1
    worst = max(worst,n)
print(f"exhaustive controls: {count}; maximum patches {worst}")
rng = Random(1233)
for seed in range(1000):
    dep = rng.randint(1, 6)
    width = rng.randint(1, 4)
    memo = {}
    code = rng.randrange(1 << 30)
    def batch_terms(stage, prefix):
        index = (code, stage, prefix)
        if index not in memo:
            memo[index] = tuple((rng.randrange(15), rng.randrange(2)) for _ in range(width))
        return memo[index]
    simulate(batch_terms, dep, width)
print("random fixed-code adaptive batch controls: 1000")
