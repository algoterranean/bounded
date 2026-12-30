"""Finite natural-arithmetic controls and symbolic tower coordinates.
No experiment on SAT runtime is implied."""
import random
rng=random.Random(1131)
counts={"clock_envelope":0,"rescale":0,"log_galois":0,"tier_height":0,"tier_dominance":0,"tower_band":0,"barriers":0}
for _ in range(6000):
    x=rng.randrange(2,200); a=rng.randrange(0,x+1)
    d=rng.randrange(2,30); C=rng.randrange(2,7)
    b=x+2; t=rng.randrange(0,b**d+1)
    H=(x+t+a+2)**C
    assert H+2<=b**((2*C+1)*d)
    counts["clock_envelope"]+=1
# No astronomical 2^d is materialized. Verify exponent bound in the
# exact-clock -> coarse-window theorem at the rescaled base m=d^B.
for k in range(10):
    r=k+4; B=2**r; L=r+k
    assert B>=L+3
    for C in range(2,8):
        D=2*C+1
        for extra in (0,1,11,500):
            d=D**L+extra
            assert d>=2
            p=d*(D*d)**L
            assert d*p<=d**(L+3)<=d**B
            assert (d+2).bit_length()<=d+1
            counts["rescale"]+=1

def clog(n):return 0 if n<=1 else (n-1).bit_length()
def L(j,n):
    for _ in range(j):n=clog(n)
    return n
def E_cap(j,n,cap):
    # return min(cap+1,E_j(n)) using exponent cutoff
    n=min(n,cap+1)
    for _ in range(j):
        n=(1<<n) if n<=cap.bit_length() else cap+1
        n=min(cap+1,n)
    return n
for n in range(300):
    for j in range(5):
        for x in range(10):
            assert (L(j,n)<=x)==(n<=E_cap(j,x,n))
            counts["log_galois"]+=1
# Each extra tier is larger in its stable domain; compare at the
# common exponential coordinate instead of expanding the physical word.
for n in [rng.randrange(16,10**14) for _ in range(2000)]:
    for j in range(4):
        u=L(j+1,n); v=L(j,n)
        assert v<=2**u
        if u>=2:
            assert v*v<=2**(u*u)
            counts["tier_height"]+=1
        for c in range(1,min(u,15)+1):
            assert v**c<=2**(u*u)
            counts["tier_dominance"]+=1
# Tower anchors j=2..5, represented by their *exponents*, never tower(2j).
# y=T_j=2^logy. The bound y^(3^(k+1))≤2^y iff logy*3^(k+1)≤y.
T=[1]
for j in range(1,6):
    T.append(1<<T[-1])
for j in range(2,6):
    y=T[j]; logy=T[j-1]
    assert y.bit_length()-1==logy
    for k in range(9):
        if logy*3**(k+1)<=y:
            for i in range(k+2):
                assert logy*3**i<=y
            counts["tower_band"]+=1
# Beyond ordinary fixed polynomial-clock growth:
# if input n=d^p admits elapsed≥2^(d^3), compare exponents to
# the maximum clock (n+2)^d, with d>p+1.
for p in range(1,15):
    for d in range(p+3,p+100):
        n=d**p
        assert n+2<=(d+2)**(p+1)
        assert (p+1)*d*d<d**3
        counts["barriers"]+=1
print(counts)
