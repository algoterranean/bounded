"""Finite combinatorial controls, not a proof of the cited bounded arithmetic results."""
from itertools import product
from math import prod,comb
from fractions import Fraction
from random import Random
rng=Random(1110)
def cube(n):return list(product((0,1),repeat=n))
def fixed(fiber):return sum(len({x[i] for x in fiber})==1 for i in range(len(fiber[0])))
def check_encoder(n,b,messages):
    fibers={}
    for x,m in zip(cube(n),messages):fibers.setdefault(m,[]).append(x)
    assert len(fibers)<=2**b
    wk=[(len(F),fixed(F)) for F in fibers.values()]
    assert all(w*2**k<=2**n for w,k in wk)
    assert sum(w*2**k for w,k in wk)<=2**(n+b)
    for c in range(n+2):
        assert 2**c*sum(w for w,k in wk if k>=b+c)<=2**n
    assert min(k for w,k in wk)<=b
    return len(wk)
def main():
    enc=fibers=probes=divs=0
    # Exhaust every 1-bit encoder on 3 independent probe bits, plus 2-bit.
    for b in (1,2):
        for code in product(range(2**b),repeat=8):
            fibers+=check_encoder(3,b,code);enc+=1
    for n in range(4,10):
        for b in range(n+1):
            for _ in range(32):
                code=[rng.randrange(2**b) for x in cube(n)]
                fibers+=check_encoder(n,b,code);enc+=1
            prefix=[int(''.join(str(x) for x in row[:b]) or '0',2) for row in cube(n)]
            fibers+=check_encoder(n,b,prefix);enc+=1
    primes=[2,3,5,7,11,13,17,19,23,29]
    for n in range(1,11):
        # Crossed rational resource points (fixed endpoints for every n).
        s=[Fraction(1,2)+Fraction(i,8*(n+1)) for i in range(n+2)]
        t=[Fraction(1,4)-Fraction(i,8*(n+1)) for i in range(n+2)]
        a=[(s[i]+s[i+1])/2 for i in range(1,n+1)]
        b=[(t[i]+t[i-1])/2 for i in range(1,n+1)]
        for bits in cube(n):
            sel=[0,n+1]+[i+1 for i,z in enumerate(bits) if z]
            assert min(s[i] for i in sel)==Fraction(1,2)
            assert min(t[i] for i in sel)==Fraction(1,8)
            for i in range(n):
                assert all(a[i]<s[j] or b[i]<t[j] for j in sel)==(not bits[i]);probes+=1
            P=prod(p for p,z in zip(primes,bits) if z) or 1
            for p,z in zip(primes,bits):
                assert (P%p==0)==bool(z);divs+=1
        for k in range(n+1):assert sum(sum(bits)==k for bits in cube(n))==comb(n,k)
    print(f'PASS: {enc} encoders; {fibers} fiber inequalities; {probes} exact profile-probe predicates; {divs} prime divisor controls.')
if __name__=='__main__':main()
