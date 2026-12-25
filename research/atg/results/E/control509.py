"""Finite controls for E509's even/odd expansion and bit-block proof.
No EF checker or PV proof certification is implemented here."""
from itertools import product
from math import prod

def coeff(v):
    e=[1]
    for x in v:
        e=[(e[j] if j<len(e) else 0)+x*(e[j-1] if j else 0)
           for j in range(len(e)+1)]
    return e

def sums(e,t):
    m=len(e)-1
    return tuple(sum(e[j]*t**(m-j) for j in range(s,m+1,2)) for s in (0,1))

total=roots=equal_pairs=0
for r,m in [(1,5),(2,4),(3,3)]:
    B=1 << (m*(r+1)+2)
    mask=B-1
    def blocks(n): return tuple((n>>(j*(B.bit_length()-1)))&mask for j in range(m+1))
    seen={}
    for v in product(range(1<<r), repeat=m):
        e=coeff(v); p,n=sums(e,B); a=prod(B-x for x in v)
        assert p==n+a and max(e)<B
        for t in range(1<<r):
            p_t,n_t=sums(e,t)
            assert abs(p_t-n_t)==prod(abs(t-x) for x in v)
            assert (p_t==n_t)==(t in v)
            roots+=1
        if a in seen:
            u=seen[a]; f=coeff(u); q,h=sums(f,B)
            assert p+h==q+n and blocks(p+h)==blocks(q+n) and e==f
            assert all(x in v for x in u)
            equal_pairs+=1
        else: seen[a]=v
        total+=1
print(f"lists={total} root_evaluations={roots} equal_product_pairs={equal_pairs}")
