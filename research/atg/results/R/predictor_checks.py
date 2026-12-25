"""R controls. Python >=3.10, run with -B and assertions enabled.

All finite paths are on at most three variables. The large-parameter
row is symbolic arithmetic. No native time is inferred.
"""
from itertools import combinations, product
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'baseline/Track_A'))
import checks as ref
if not __debug__:
    raise RuntimeError("Assertions required")


def fixed_controls():
    # Exactly the baseline 2,951 abstract formulas, with v1 variable indexing.
    clauses = [tuple(i * s for i, s in zip(I, signs))
               for k in range(1, 4)
               for I in combinations((1, 2, 3), k)
               for signs in product((-1, 1), repeat=k)]
    histories = {}
    count = sat = tests = nearest_advantage = nearer_history = 0
    path_histogram = {}
    first = None
    for size in range(1, 4):
        for cs in combinations(clauses, size):
            count += 1
            F = ref.cnf(cs)
            m = max(abs(i) for c in cs for i in c)
            words = tuple(map(''.join, product('01', repeat=m)))
            good = {x for x in words if ref.V(F, x)}
            assert not any(ref.V(F, x + '0') for x in words)
            if not good:
                continue
            sat += 1
            # Directly tabulate legal first-false-clause edges for eight or fewer states.
            edges = {}
            for x in words:
                if x in good:
                    continue
                c = next(c for c in cs if not any(
                    (i > 0) == (x[abs(i) - 1] == '1') for i in c))
                edges[x] = {x[:j] + str(1 - int(x[j])) + x[j+1:]
                            for j in {abs(i) - 1 for i in c}}
            def dist(x, y):
                return sum(a != b for a, b in zip(x, y))
            for x in words:
                tests += 1
                r = min(dist(x, y) for y in good)
                reached = {x}
                for _ in range(r):
                    assert reached.isdisjoint(good)
                    reached = set.union(*(edges[z] for z in reached))
                assert reached & good
                path_histogram[r] = path_histogram.get(r, 0) + 1
            hist = histories.setdefault(len(F), [])
            ranks = []
            selected = min(good)
            for d, old in enumerate(reversed(hist[-min(4, int(len(F)**.5)):]), 1):
                x = old[:m].ljust(m, '0')
                r = min(dist(x, y) for y in good)
                ranks.append((r, d, x))
                if r < dist(x, selected):
                    nearest_advantage += 1
                    if first is None:
                        first = dict(F=F, predictor=x, rank=d,
                                     supplied=selected, all_answers=sorted(good),
                                     min_path=r)
            if ranks and min(ranks)[0] < ranks[0][0]:
                nearer_history += 1
            hist.append(selected)
    assert count == 2951 and first is not None
    return dict(formulas=count, satisfiable=sat, word_tests=tests,
                min_flips=path_histogram, better_than_supplied=nearest_advantage,
                first_example=first, older_beats_latest=nearer_history)


def block_controls():
    seen = {}
    for b in (0, 1):
        clauses = [[i if not x else -i, j if not y else -j]
                   for i, j in [(1, 2)] for x, y in product((0, 1), repeat=2)
                   if (x, y) != (b, b)]
        F = ref.cnf(clauses)
        assert len(F) == 81
        assert {w for w in ('00', '01', '10', '11') if ref.V(F, w)} == {str(b)*2}
        assert {x for c in clauses for x in c} == {1, -1, 2, -2}
        seen[b] = dict(clauses=clauses, length=len(F))
    h, c = 280, 2
    u = 1 << (h // 7)
    B = (c + 3) * (h // 7)
    M = h * B
    n = 18 * M * M + 63 * M
    assert n < u and u**2 * (3*n + 2*M + 10) < 2**(h//2)
    assert 2**B > u**2 + u**c
    return dict(blocks=seen, arithmetic_only=dict(h=h, c=c, B=B, n=n, u=u,
                                                  min_pair_distance=2*h))


if __name__ == '__main__':
    print(json.dumps(dict(control=fixed_controls(), obstruction=block_controls()), indent=2))
