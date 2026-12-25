"""Finite sanity control for E469 budget rectangle monotonicity.
Toy first-passing times are not the original native interpreter, and this
test is not a proof of any actual clock coverage.
"""
from itertools import product
# rows = represented e, cols = ordered meta code; 0 means never succeeds.
# Completion after first success stays frozen.
def bad(A,m,k,B):
    return {e for e in range(m)
            if all(not A[e][c] or A[e][c]>B for c in range(k))}
count=0
for vals in product(range(3),repeat=6):
    A=[vals[:3],vals[3:]]
    for ml,me in ((1,1),(1,2),(2,2)):
        for kl in range(1,4):
            for ke in range(1,kl+1):
                for Bl in range(3):
                    for Be in range(Bl+1):
                        assert bad(A,ml,kl,Bl)<=bad(A,me,ke,Be)
                        count+=1
# Reducing input bound while also reducing code list can destroy coverage.
A=[(0,1),(1,0)]
assert not bad(A,2,2,1)
assert bad(A,1,1,1)=={0}
print(f"E469 control passed: {count} budget rectangle inclusions; diagonal shrink counterexample")
