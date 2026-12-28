from itertools import product
import math
r=16; q=2*r+1; m=14
# first site singleton for wire 12, second for 02, third for 01.
B={}
for a,b in [(0,1),(0,2),(1,2)]:
    # block order at each site is by pair; at singleton allocate one.
    pairlist=[(0,1),(0,2),(1,2)]
    offsets=tuple(sum(r if v in p else 1 for p in pairlist[:pairlist.index((a,b))]) for v in range(3))
    for j in range(r):
        ix=tuple(offsets[v]+(j if v in (a,b) else 0) for v in range(3))
        B[ix]=1
X={(i,i,i):1 for i in range(q)}
X.update({(0,i,i):1 for i in range(1,r)})
assert sum(B.values())==sum(X.values())==3*r
for v in range(3):
    rows={}
    for ix,c in B.items():
        assert c==1
        rows.setdefault(ix[v],set()).add(tuple(x for i,x in enumerate(ix) if i!=v))
    assert len(rows)==q
    assert sum(map(len,rows.values()))==3*r
    assert len(set.union(*rows.values()))==3*r # disjoint support, unit pivot
assert q**15*4**12 > 3**15*r**10*5**15
assert q**3 < 6**3*r**2
assert 6**m > (3*r)**5 > 3**m > 2**m
# actual mixed shear difference
def shear(T,v,a,b):
    O=T.copy()
    for ix,c in T.items():
        if ix[v]==a:
            j=list(ix); j[v]=b; j=tuple(j)
            O[j]=O.get(j,0)+c
    return O
a=next(iter(B)); b=tuple((x+1)%q for x in a)
D={}
for mask in product([False,True],repeat=3):
    T=B.copy()
    for v,on in enumerate(mask):
        if on: T=shear(T,v,a[v],b[v])
    for ix,c in T.items(): D[ix]=D.get(ix,0)+(-1)**(3-sum(mask))*c
assert {ix:c for ix,c in D.items() if c}=={b:1}
# prime-specific Bezout example
p=2**m; s=3**m
a=pow(p,-1,s); b=(1-p*a)//s
for k in range(6):
    aa=a+s*k; bb=b-p*k
    if math.gcd(aa,6)==math.gcd(bb,6)==1:
        break
else: raise AssertionError
assert p*aa+s*bb==1
# odd path kernel normalization on three tensors, symbolic in independent coords
A=[(2,0,0),(0,3,0),(0,0,2),(3,0,0)]
W=[(0,0,0)]
for u in A: W.append(tuple(x-y for x,y in zip(u,W[-1])))
target=(1,-5,9)
V=tuple(target[j]-sum(x[j] for x in W) for j in range(3))
W=[tuple(x+(-1)**i*y for x,y in zip(u,V)) for i,u in enumerate(W)]
assert tuple(map(sum,zip(*W)))==target
assert [tuple(x+y for x,y in zip(u,v)) for u,v in zip(W,W[1:])]==A
print('B/X: 48 entries each, all 3 B cuts 33 disjoint primitive pivots')
print('strict exact entropy/precision thresholds: OK')
print('8 orbit mixed difference: exact basis tensor', tuple((x+1)%q for x in next(iter(B))))
print('Bezout selected-prime unit factors:',aa,bb)
print('odd path normalization: OK')
