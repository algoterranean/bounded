from itertools import product, combinations
from fractions import Fraction
from math import comb, gcd

def det(a):
    if not a:return 1
    return sum((-1)**j*a[0][j]*det([r[:j]+r[j+1:] for r in a[1:]]) for j in range(len(a)))
def B(t):
    return [[int(i!=j) if t or (i<3 and j<3) else int(i==j and i>=3) for j in range(5)] for i in range(5)]
counts=[0,0,0,0]
for t in (0,1):
    matrix=B(t)
    ds=[1]
    for k in range(1,6):
        d=0
        for r in combinations(range(5),k):
            for c in combinations(range(5),k):
                d=gcd(d,abs(det([[matrix[i][j] for j in c] for i in r])))
                counts[0]+=1
        ds.append(d)
    assert ds==[1,1,1,1,1,2**(1+t)]
    assert matrix[0][3]==t
    for n in range(1,8):
        a=1+t
        vals=[sum(seq)*a for seq in product((0,0,0,0,1),repeat=n)]
        for s in range(1,2*n+2):
            assert sum(v<s for v in vals)==sum(comb(n,j)*4**(n-j) for j in range(n+1) if a*j<s)
            counts[1]+=1
        assert sum(vals)==n*a*5**(n-1)
        assert sum(Fraction(1,2)**v for v in vals)==(4+Fraction(1,2)**a)**n
        counts[2]+=2
for n in range(1,4):
    for mask in range(1<<(1<<n)):
        for z in range(1<<n):
            t=(mask>>z)&1
            for x,y in product(range(8),repeat=2):
                a=(x<5 and y<5)
                b1=a and x!=y
                b0=a and ((x<3 and y<3 and x!=y) or (x==y and x>=3))
                g=(a,b1,b0, bool(t and b1 or not t and b0))
                # all gate bits uniquely determined, true output only for valid relation.
                accept=g[-1]
                assert accept == (a and bool(B(t)[x][y]))
                assert int(accept and x==0 and y==3)==int(t and x==0 and y==3)
                counts[3]+=1
print("determinant minors, precision, valuation/weighted spectral, gate controls:", *counts)
