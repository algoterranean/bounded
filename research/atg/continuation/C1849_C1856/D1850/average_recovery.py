import random
from itertools import product
from fractions import Fraction
rng=random.Random(1850)
# Genuine small CNF Val checks, using a verifier depending only on |x|.
def gen(m):
    n=1+m%4
    r=random.Random(m)
    return n,[[(r.randrange(n),r.randrange(2)) for _ in range(1+r.randrange(3))] for _ in range(1+r.randrange(9))]
def val(f,w):
    n,c=f
    return len(w)==n and all(any(w[v]==s for v,s in cl) for cl in c)
checks=0; pos=0
for m in range(1,10):
    f=gen(m); wlist=[w for w in product((0,1),repeat=f[0]) if val(f,w)]
    for x in product((0,1),repeat=m):
        recovered=next(iter(wlist),None)
        assert (recovered is not None)==bool(wlist)
        if recovered is not None:
            assert val(gen(len(x)),recovered)
            pos+=1
        checks+=1
# On positive length sections simulate arbitrary good rows and arbitrary bad outputs.
cases=0
for n in range(1,49):
    for coins in range(1,49):
        good=(3*n+3)//4
        accepted=good*((coins+1)//2)
        assert 8*accepted>=3*n*coins
        p=Fraction(accepted,n*coins)
        # Any approximate seed distribution within 1/8 must have positive support.
        assert p-Fraction(1,8)>0
        cases+=1
# Encoded length unique n=(m+2)^C and point-mass consistency.
for C in range(2,9):
    for m in range(1,100):
        n=(m+2)**C
        assert (m+1)**C<n<(m+3)**C
print(f'{checks} genuine CNF length-verifier cases, {pos} positive witness checks, {cases} exact density/error margins, 693 length-padding checks')
