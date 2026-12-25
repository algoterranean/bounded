"""Finite rational-guard and marked count controls for PI-188.
These do not test circuit asymptotics or deductive-theory nonproof."""
from fractions import Fraction
from itertools import product
P=sorted({Fraction(i,j) for j in range(1,6) for i in range(j+1,5*j+1)})
guards=0
for a,b in zip(P,P[1:]):
    for h in range(1,13):
        for t in range(0,25):
            # Increasing exponent relaxes ≤ and tightens ≥.
            x=t**a.denominator-h**a.numerator
            y=t**b.denominator-h**b.numerator
            assert x>0 or y<=0
            assert y<0 or x>=0
            guards+=2
rows=0
for n in range(1,11):
    for x in product((0,1),repeat=n):
        Y=[[int(j==sum(x[:i])) for j in range(n+1)] for i in range(n+1)]
        assert Y[0][0] and sum(Y[0])==1
        for i in range(n):
            assert sum(Y[i+1])==1
            assert Y[i+1]==[Y[i][j] if x[i]==0 else (Y[i][j-1] if j else 0) for j in range(n+1)]
        assert any(Y[n][n//2+1:])==(sum(x)>n//2)
        rows+=1
print("PI188 guard implications",guards,"marked count arrays",rows)
