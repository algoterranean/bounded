"""Finite scan invariant from X38d. No simulation of the packed emitter."""
from itertools import product
tests = 0
for M in (2, 4, 8, 16):
    for L in range(1, 5):
        for r in product((1, M-1, M, M+1, 2*M-1, 2*M, 2*M+1, 3*M, 4*M), repeat=L):
            n = sum(x+2 for x in r)+2
            if n > M*M or max(r) <= 2*M:
                continue
            for mod in (2, 3):
                a = [i % mod == 1 for i in range(max(r)+1)]
                A = [None] + a[1:2*M+1]
                t = 1
                for x in r:
                    anchors = [i for i in range(t+2, t+x+2) if i % M == 0]
                    for i in range(1, x+1):
                        if i >= len(A):
                            A.append(False)
                    if len(anchors) >= 2:
                        A[x] = a[x]
                    t += x+2
                assert len(A) == len(a) and all(A[x] == a[x] for x in r)
                tests += 1
print(tests)
