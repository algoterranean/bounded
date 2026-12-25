#!/usr/bin/env python3
"""Finite arithmetic controls only; not a test of the asymptotic circuit theorem."""
import itertools
import math
import random


def residue_test(child_values, p, a, residue):
    """Evaluate the elementary-symmetric digit construction on Boolean values."""
    mod = p**a
    n = len(child_values)
    # Dynamic polynomial e_j on the given Boolean point, over GF(p).
    e = [1] + [0]*min(n, p**(a-1))
    for x in child_values:
        for j in range(len(e)-1, 0, -1):
            e[j] = (e[j] + x*e[j-1]) % p
    result = 1
    for h in range(a):
        index = p**h
        digit = e[index] if index < len(e) else 0
        expected = (residue//index) % p
        result = result*(1 - pow((digit-expected)%p, p-1, p)) % p
    return result


def dot(a,b,m):
    return sum(x*y for x,y in zip(a,b)) % m


def main():
    digits = 0
    norms = 0
    rng = random.Random(326)
    for p,a in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
        M = p**a
        for n in range(9):
            for bits in itertools.product((0,1),repeat=n):
                s = sum(bits)
                for residue in range(M):
                    assert residue_test(bits,p,a,residue)==(s%M==residue)
                    digits += 1
        for _ in range(40):
            n = rng.randrange(1,9)
            rows = rng.randrange(1,6)
            rank = rng.randrange(1,4)
            V = [[rng.randrange(M) for _ in range(n)] for _ in range(rank)]
            U = [[rng.randrange(M) for _ in range(rank)] for _ in range(rows)]
            S = [[0]*n for _ in range(rows)]
            for row in S:
                row[rng.randrange(n)] = rng.randrange(M)
            W = [[(sum(U[j][l]*V[l][i] for l in range(rank))+S[j][i])%M
                  for i in range(n)] for j in range(rows)]
            for y in itertools.product((0,1),repeat=n):
                shared = [dot(v,y,M) for v in V]
                for j in range(rows):
                    reconstructed = (dot(U[j],shared,M)+dot(S[j],y,M))%M
                    assert reconstructed == dot(W[j],y,M)
                    # Shared one-hot residue representation has exactly one true bit.
                    assert all(sum(v==r for r in range(M))==1 for v in shared)
                    norms += 1
    print(f"E326 modular digit checks {digits}, low-rank/sparse normalization checks {norms}")


if __name__ == '__main__':
    main()
