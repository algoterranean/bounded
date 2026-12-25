"""Finite controls for D40. No external imports or SAT oracle."""
from itertools import product


def B(x):
    a, b = x & 1, x >> 1
    return b | ((a ^ b) << 1)


def path(x):
    lo, hi = x & 3, x >> 2
    y = B(lo) | (B(hi) << 2)
    return (x, B(lo) | (hi << 2), y,
            B(lo) ^ lo | (hi << 2), x ^ y)


rows = [path(x) for x in range(16)]
assert all(len(set(layer)) == 16 for layer in zip(*rows))
assert all((row[0] ^ row[2] ^ row[4]) == 0 for row in rows)
count = 0
for row, mask in product(rows, range(16)):
    true = tuple((entry & mask).bit_count() % 2 for entry in row)
    edges = [(0, 1), (1, 2), (0, 3), (3, 4)]
    allowed = [bits for bits in product(range(2), repeat=5)
               if all(bits[i] ^ bits[j] == true[i] ^ true[j]
                      for i, j in edges)]
    assert len(allowed) == 2
    assert [a for a in allowed if a[0] ^ a[2] ^ a[4] == 0] == [true]
    count += 1


def score(guess, target):
    return sum(0 if x == 2 else (1 if x == y else -1)
               for x, y in zip(guess, target))


def weight(guess, target):
    return max(score(tuple((fill if x == 2 else x) ^ flip for x in guess),
                     target) for fill, flip in product(range(2), repeat=2))


tests = 0
for x, y in product(product(range(2), repeat=2), repeat=2):
    candidates = list(product(range(3), repeat=2))
    scores = {z: (score(z, x), score(z, y)) for z in candidates}
    weights = {z: (weight(z, x), weight(z, y)) for z in candidates}
    for a, b, c, d in product(candidates, repeat=4):
        mx = max(weights[a][0], weights[b][0])
        my = max(weights[c][1], weights[d][1])
        assert all(abs(scores[i][0] + scores[j][1]) <= mx + my
                   for i, j in product((a, b), (c, d)))
        tests += 1
print("D40 layer and list checks", count, tests)
