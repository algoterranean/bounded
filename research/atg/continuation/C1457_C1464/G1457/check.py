from fractions import Fraction
from itertools import product
from math import prod
rounds=crt=grid=0
for N in range(1,9):
    modulus=2**(2*N)
    for bit,g,e in product((0,1),range(-5,6),(-1,0,1)):
        C=Fraction(bit-g*modulus)-Fraction(e,modulus)
        for approx in (Fraction(-1,8),Fraction(0),Fraction(1,8)):
            assert round(C+approx)%modulus==bit
            rounds+=1
for L,N in product(range(1,9),range(1,6)):
    ps=(2,3,5,7)
    b=L*N//4+1
    moduli=[p**b for p in ps]
    assert prod(moduli)>2**(L*N)
    for count in range(2**L+1):
        assert (all(count**N%q==0 for q in moduli))==(count==0)
        crt+=1
for K,N in product(range(1,6),range(1,8)):
    c=2*K+3
    den=2**(2*K*N)
    for j in range(-32,33):
        E=Fraction(j,den)
        if abs(E)<=Fraction(1,2**(c*N)):
            assert j==0
        grid+=1
print("two-error rounding, CRT zero detection, dyadic grid controls:",rounds,crt,grid)
