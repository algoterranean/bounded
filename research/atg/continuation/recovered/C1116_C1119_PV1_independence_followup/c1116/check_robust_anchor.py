from itertools import product
from random import Random
rng=Random(1116)
# Diagonal arithmetic: chosen k defeats every fixed decoder multiplier
# and every fixed scale r once k is sufficiently large.
scales=0
for k in range(2,40):
    for L in range(1,15):
        reservoir=k**k*L
        for r in range(1,k):
            b=k**r*L
            for c in range(1,k+1):
                assert c*b<=reservoir
                scales+=1
        inf=k**(k//2)*L
        assert k*inf<=reservoir
# Encode a finite list of actual hint words (unary length delimiters).
def pack(vs):
    return ''.join('1'*len(v)+'0'+v for v in vs)
def unpack(s):
    vs=[]
    while s:
        k=s.index('0')
        vs.append(s[k+1:k+1+k]); s=s[k+1+k:]
    return vs
packs=0
for _ in range(10000):
    n=rng.randrange(0,18); b=rng.randrange(1,20); c=rng.randrange(0,6)
    words=[''.join(rng.choice('01') for _ in range(rng.randrange(c*b+1))) for _ in range(n)]
    z=pack(words)
    assert unpack(z)==words and len(z)==sum(2*len(v)+1 for v in words)
    assert len(z)<=n*(2*c+1)*b
    packs+=1
# Finite helped portfolio obstruction: every source witness hits some old
# target under a permitted hint iff no source witness avoids all.
controls=0
for wcount,hcount,dcount in product(range(1,5),range(1,5),range(1,5)):
    for _ in range(100):
        F={w for w in range(wcount) if rng.getrandbits(1)}
        V={(d,w,h) for d in range(dcount) for w in range(wcount) for h in range(hcount) if rng.getrandbits(1)}
        A={w for w in F if not any((d,w,h) in V for d in range(dcount) for h in range(hcount))}
        covers=all(any((d,w,h) in V for d in range(dcount) for h in range(hcount)) for w in F)
        assert covers==(not A)
        controls+=1
print(f"PASS: {scales} superlog scale comparisons; {packs} actual hint encodings; {controls} helped finite-portfolio equivalences.")
