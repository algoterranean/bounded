"""PI-3, independent finite check on two 8-bit blocks over F16."""
import json
from fractions import Fraction
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")

def mul(a,b):
    # Reduce modulo X^4+X+1 over F2.
    v=0
    while b:
        if b&1:
            v ^= a
        b >>= 1
        a <<= 1
        if a&16:
            a ^= 19
    return v

def sign(x):
    return (-1)**x.bit_count()

def parity(x):
    return x.bit_count()&1

words=range(256)
colors=[mul(x>>4,x&15)&3 for x in words]
for c in range(1,4):
    for w in words:
        assert abs(sum(sign(x&w)*sign(colors[x]&c) for x in words))==16
h=[[sum(4*sign(x&w) for x in words if colors[x]==z) for w in words] for z in range(4)]
assert [row[0] for row in h]==[304,240,240,240]
assert max(abs(v) for row in h for v in row[1:])==48
ratio=max(Fraction(abs(v),row[0]) for row in h for v in row[1:])
bound=(1+2*ratio)**2-1
assert bound==Fraction(24,25)
# Masks act on pairs (x,y) as 8-bit low x and high y. Include mixed,
# local and dense cases. Duplicating equations does not increase rank.
cases=[
    (0x1234,0x4321),
    (0x0003,0x5500),
    (0xFF01,0xFE01),
    (0x7702,0x7702),
    (0x0020,0x0002),
    (0x1100,0x2200),
]
observations=[]
for a,b in cases:
    U={0,a,b,a^b}
    def r(S):
        return sum((u&~S)==0 for u in U).bit_length()-1
    A=max([0,255,65280,65535],key=lambda S:r(S)-S.bit_count()//8)
    V={u&~A for u in U}
    for S in (0,255,65280,65535):
        if A&S:
            continue
        assert sum((u&~S)==0 for u in V)==1<<(r(A|S)-r(A))
        assert r(A|S)-r(A)<=S.bit_count()//8
    counts={}
    for x,y in product(words,repeat=2):
        v=x|(y<<8)
        if v&A or parity(v&a) or parity(v&b):
            continue
        key=(colors[x],colors[y])
        counts[key]=counts.get(key,0)+1
    assert len(counts)==4**(2-A.bit_count()//8)
    if A==0:
        for (i,j),n in counts.items():
            assert n*16*len(V)==sum(h[i][u&255]*h[j][u>>8] for u in V)
    observations.append([a,b,A,len(counts),min(counts.values())])
print(json.dumps(dict(sign_tests=3*256,ratio=str(ratio),two_block_bound=str(bound),
                      masks_discarded_colors_minimum=observations),indent=2))
