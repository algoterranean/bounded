from itertools import combinations, product
from fractions import Fraction
from math import comb

# All outputs not in a tiny explicit image; each allowed safe acceptance set
# has <=1/2 density among nonimages. Exact finite independent-reservoir counts.
U = tuple(range(6))
accept = tuple(set(c) for size in range(4) for c in combinations(U, size))
checks = 0
for N in range(1, 7):
    rows = tuple(product(U, repeat=N))
    cnt = 0
    for A in accept:
        actual = sum(all(x in A for x in r) for r in rows)
        assert actual == len(A)**N
        assert Fraction(actual, len(rows)) <= Fraction(1, 2**N)
        checks += 1
    # All individual acceptance sets permitted, chosen adaptively AFTER reservoir.
    successes = sum(len(set(r)) <= 3 for r in rows)
    assert Fraction(successes, len(rows)) <= min(Fraction(1), Fraction(len(accept), 2**N))
    print(N, len(rows), successes, Fraction(successes, len(rows)))
    checks += 1
# Run exact quantitative bound for byte-budget sizes (symbolic integer exponents).
for n in range(2,20):
    for c in range(1,5):
        bits = n**c
        N = n**(c+2)
        assert N > bits + 1
        assert bits + 1 - N < 0
        checks += 1
print('passed', checks, 'finite counting/budget controls')
