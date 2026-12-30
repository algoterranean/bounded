from itertools import product
from math import gcd,comb,prod
from fractions import Fraction
from collections import Counter
checks=0; power=0; local=0
for n in range(1,7):
    for m in range(1,5):
        for b,c in product((0,1),repeat=2):
            for bcount in ([1,2**n] if b else [0]):
                for ccount in ([1,2**m] if c else [0]):
                    rows=[1,37]+[19]*bcount+[37]*(2**n-bcount)+[13]*ccount+[37]*(2**m-ccount)
                    delta=0
                    for x in rows: delta=gcd(delta,x-1)
                    assert delta==36//(2**b*3**c); checks+=1
                    for p,k in [(2,b),(3,c)]:
                        def val(x):
                            j=0
                            while x%p==0: x//=p;j+=1
                            return j
                        assert val(delta)==2-k
                        assert (1+Fraction(1,p**(2-k)))/(1+Fraction(1,p**2))==Fraction(6,5)**k; local+=1
                        for N in range(1,8):
                            exponents=Counter({j*(2-k):comb(N,j) for j in range(N+1)})
                            for s in range(1,2*N+2):
                                r=sum(v for t,v in exponents.items() if t<s)
                                assert r==sum(1 for x in product((0,1),repeat=N) if sum(x)*(2-k)<s); power+=1
print(f'{checks} multiplicity-independent Smith profiles, {local} same-scale local ratios, {power} power precision counts')
import random
rng=random.Random(1447); extracts=0
for _ in range(1600):
    rows=[rng.choice((36,18,12)) for _ in range(rng.randrange(2,8))]
    t=rng.randrange(1,5)
    for p,active in [(2,18),(3,12)]:
        assert all((d//p)%p==(d==active) for d in (36,18,12))
        combos=[([rng.choice(rows) for _ in range(t)],rng.randrange(-3,4)) for _ in range(10)]
        s=sum(k*prod(z) for z,k in combos)
        if s%(p**(2*t)):
            assert any(k and active in z for z,k in combos)
        u=sum(k*prod(d//p for d in z) for z,k in combos)
        if u%p:
            assert any(k%p and all(d==active for d in z) for z,k in combos)
        extracts+=1
print(f'{extracts} sparse prime-power extraction and normalized-product controls')
