"""Finite checks for R36. Python 3.10+, no dependencies."""
from itertools import product
from math import prod


def times(x, y):
    a = 0
    while x:
        if x & 1:
            a ^= y
        y <<= 1
        x >>= 1
    return a


def coeff(p, y, d, m):
    return (times(p, y) >> (d * (m-1))) & ((1 << m)-1)


def check():
    tests = 0
    for d, m in [(1, 4), (2, 3), (3, 2), (4, 2)]:
        n = 1 << m
        zero = 0
        for xs in product(range(n), repeat=d):
            p = 1
            for x in xs:
                p = times(p, x)
            assert bool(p) == bool(prod(xs))
            zero += int(p == 0)
            for xi in range(1, n):
                coeffs = [coeff(p, 1 << i, d, m) for i in range((d+1)*m)]
                assert any((xi & z).bit_count() % 2 for z in coeffs) == bool(p)
                tests += 1
        assert zero == n**d - (n-1)**d
    # For two parties and one bit, disallowing H is itself H+1.
    # For three parties check every scalar combination of proper monomials.
    witnesses = 0
    for k in (2, 3, 4):
        size = 1 << k
        rows = [sum(1 << a for a in range(size) if a & b == b) for b in range(size)]
        h = rows[-1]
        for mask in range(1 << (size-1)):
            w = h
            for i, row in enumerate(rows[:-1]):
                if mask & (1 << i):
                    w ^= row
            assert w != (1 << size)-1
            witnesses += 1
    print("R36 central products and omitted inputs", tests, witnesses)


if __name__ == '__main__':
    check()
