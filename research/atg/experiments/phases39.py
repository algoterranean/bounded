"""E39a schedule controls extracted from the report."""
cases=0
from itertools import product
for M in (2, 4, 8, 16):
    for r in product(range(1,3*M+2), repeat=2):
        cases+=1
        p = 1
        for i in r:
            marks = [v for v in range(p+2,p+2+i) if v%M == 0]
            assert marks or i <= 2*M
            for j in range(3*(i+2)):
                step = 15*p + 5*j
                assert 15*p <= step < 15*(p+i+2)
            p += i+2
print('phase checks',cases)
