from itertools import product
from random import Random
rng=Random(2982)
R=[4]*6+[2]*12+[6,4,6]
K=4**6*2**12*6*4*6
def enc(xs,rs):
    z=0
    for x,b in zip(xs,rs):
        assert 0<=x<b
        z=z*b+x
    return z
def dec(z,rs):
    xs=[]
    for b in reversed(rs):
        z,x=divmod(z,b);xs.append(x)
    assert z==0
    return list(reversed(xs))
# Lean digits encode the first coordinate as least significant; tails
# encode left component as higher-radix. Actual coordinate order:
# mem6 reversed, origin6 reversed, carry6 reversed, then j,p,tag.
checks=0
for q in (0,1,3,100,100000):
    for _ in range(300):
        s=rng.randrange(q+2); xs=[rng.randrange(x) for x in R]
        z=K*s+enc(xs,R); ss,r=divmod(z,K)
        assert ss==s and dec(r,R)==xs
        checks+=1
print('explicit radix count K',K,'state roundtrips',checks)
