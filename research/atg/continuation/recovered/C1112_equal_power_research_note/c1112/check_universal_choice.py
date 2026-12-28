"""Finite controls only: first-halt invariants and abstract profile semantics."""
from itertools import product

machines = traces = guards = comparisons = 0
for nstates in range(2, 6):
    for step in product(range(nstates), repeat=nstates):
        for initial in range(nstates):
            for halt in range(nstates):
                machines += 1
                rows = [initial]
                for _ in range(2 * nstates):
                    rows.append(step[rows[-1]])
                first = [t for t in range(len(rows)) if rows[t] == halt and halt not in rows[:t]]
                assert len(first) <= 1
                for t in range(len(rows)):
                    for m in range(len(rows)):
                        rt, rm = rows[:t+1], rows[:m+1]
                        assert rt[:min(t,m)+1] == rm[:min(t,m)+1]
                        comparisons += 1
                for t in range(len(rows)):
                    traces += 1
                    for i in range(nstates.bit_length()+1):
                        bit = (rows[t] >> i) & 1
                        if t in first:
                            assert not (bit == 0 and bit == 1)
                            assert all(((rows[m] >> i) & 1) == bit for m in first)
                        guards += 1
# Abstract models: one no-halt model plus every finite halting output profile.
profiles = pairs = 0
for n in range(1,9):
    cube = list(product((0,1), repeat=n))
    world = [None] + cube
    def models(p):
        return {w for w in world if w is None or w[:len(p)] == p}
    for k in range(n+1):
        for p in product((0,1), repeat=k):
            mp = models(p)
            assert None in mp and len(mp) == 1 + (1 << (n-k))
            profiles += 1
    for i,p in enumerate(cube):
        for q in cube[i+1:]:
            assert models(p) & models(q) == {None}
            pairs += 1
print(f"PASS: {machines} finite deterministic machines; {traces} prefixes; "
      f"{comparisons} prefix comparisons; {guards} bit controls; "
      f"{profiles} finite guard profiles; {pairs} distinct-profile joins.")
