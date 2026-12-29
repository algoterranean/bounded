from fractions import Fraction as Q
from itertools import product

# Fixed synthetic acceptors indexed by binary code; accept only true members
# of their designated languages. The test checks account algebra, not complexity.
def code_accept(i, x):
    return (int('1'+x,2)+i) % (i%4+2) == 0

def word(j):
    return bin(j+1)[3:]

def dC(bits, cap=7):
    money = [Q(1,2**i) for i in range(1,cap+1)]
    for j,b in enumerate(bits):
        x=word(j)
        for i in range(1,min(cap,len(x)+1)+1):
            if code_accept(i,x):
                money[i-1] *= 2*b
    return sum(money,Q(1,2**cap))

def dZ(bits,cap=7):
    money=[Q(1,2**(m+1)) for m in range(cap)]
    for j,b in enumerate(bits):
        m=len(word(j))
        if m < cap:
            money[m] *= 2*(1-b)
    return sum(money,Q(1,2**cap))

checks=0
for n in range(11):
    for bits in product(range(2), repeat=n):
        for d in (dC,dZ):
            assert 2*d(bits)==d(bits+(0,))+d(bits+(1,))
            checks+=1

# Exact integer inverse for the q-specific scale and distinct output lengths.
for q in range(1,9):
    powers={n**(q+1):n for n in range(1,100)}
    assert len(powers)==99
    for m,n in powers.items():
        assert m==n**(q+1)
        lo,hi=1,m
        while lo<=hi:
            k=(lo+hi)//2
            v=k**(q+1)
            if v<m:lo=k+1
            elif v>m:hi=k-1
            else:break
        assert k==n
        checks+=1
for q in range(1,8):
    for n in range(2,100):
        m=n**(q+1)
        assert n**q < m
        checks+=1
print("finite fair-account / exact length checks:",checks)
