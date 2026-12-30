from random import Random
from itertools import product
r=Random(1699)
# Arithmetic finite approximations to the nonstandard construction.
# For finite requested k, b exceeds all modeled bounds and remains below q,
# while its binary length and the packed parameter length stay much shorter.
count=0
for l in range(20,161):
    n=2**l
    q=2**(n.bit_length()**2)
    assert q.bit_length()<=n
    for K in (1,2,3,5):
        p0=n**K
        for k in range(1,max(2,l//(2*K))):
            b=n**(2*K*k+3)
            assert b<=q and b.bit_length()<=n
            psize=4*(p0+b.bit_length()+32)
            assert (psize+8)**k < b
            assert b.bit_length()<=q.bit_length()<=n
            count+=1
# Explicit finite framing fixture uses full padding bytes, not size token.
def pack(c,v):return len(c).to_bytes(4,'big')+c+v
def unpack(z):
    if len(z)<4:return None
    k=int.from_bytes(z[:4],'big')
    if k>len(z)-4:return None
    return z[4:4+k],z[4+k:]
def accept(z,b):
    g=unpack(z);return g is not None and g[0]==b'verified' and len(g[1])==b
checks=0
for b in range(128):
    good=pack(b'verified',bytes(r.randrange(256) for _ in range(b)))
    assert accept(good,b) and len(good)>=b
    for bad in (pack(b'verified',bytes(b+1)),pack(b'incorrect',bytes(b)),b,good[:3]):
        if isinstance(bad,int):continue
        assert not accept(bad,b);checks+=1
    checks+=1
print('finite short-code/long-pad arithmetic controls',count,'explicit padding frame controls',checks)
