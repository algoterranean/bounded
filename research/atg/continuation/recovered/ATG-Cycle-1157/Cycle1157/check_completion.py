from itertools import product
from random import Random
R=Random(1157)
grid=0
for p in range(0,7):
    for q in range(0,7):
        for A in product([False,True], repeat=p):
            for B in product([False,True], repeat=q):
                assert all(a or b for a in A for b in B)==(all(A) or all(B))
                grid+=1
guards=0
# Toy well-founded bound controls with a(s) increasing slowly.
def a(s): return max(1,(s+4).bit_length().bit_length()-1)
for s in range(1,400):
    t=(s+2)**a(s)
    for b in (4,8,16):
        N=(2*t+2)**b
        assert 2*t<N and (2*t)**b<=N
        guards+=1
# exponent budget for uniform verifier circuits: exponent c of solver/compilation
recurrences=0
for c in range(1,13):
    for overhead in range(1,8):
        b=4*c
        D=4*overhead+4
        # N^overhead * (N^(D/b))^c <= N^(D/2) with slack
        assert overhead*b+D*c < D*b
        recurrences+=1
print(f"grid truth controls: {grid}; strict padding controls: {guards}; recurrence exponent checks: {recurrences}")
