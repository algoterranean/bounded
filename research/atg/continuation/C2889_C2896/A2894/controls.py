"""Restoring binary division and exact finite all-seed parity SC acceptance."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def rem(x,p):
    q=r=0;prefix=0
    for bit in map(int,bin(x)[2:]):
        prefix=2*prefix+bit;v=2*r+bit
        if v<p:q,r=2*q,v
        else:q,r=2*q+1,v-p
        assert prefix==p*q+r and 0<=r<p
    assert (q,r)==divmod(x,p)
    return r
checks=0
for p in (3,5,7,11,19,31):
    for a,b,c in product(range(min(p,8)),repeat=3):
        assert rem(rem(a*b,p)*c,p)==rem(a*rem(b*c,p),p)
        assert rem(a*rem(b+c,p),p)==rem(rem(a*b,p)+rem(a*c,p),p)
        checks+=2
print('restoring modular arithmetic checks',checks)

# Degree-2 odd-charge triangle, exact native clause-product, exhaustive
# physical seed boxes. Cubic asymptotic proof is graph argument in NOTE.
p=11;edges=((0,1),(1,2),(2,0));charge=(1,0,0);V=3
inc=[tuple(i for i,e in enumerate(edges) if v in e) for v in range(V)]
clauses=[]
for v,I in enumerate(inc):
    for bits in product((0,1),repeat=len(I)):
        if sum(bits)%2!=charge[v]:clauses.append(tuple((e,not b) for e,b in zip(I,bits)))
raw=N.encode_formula(clauses)
assert all(not N.raw_verify(raw,b) for b in product((0,1),repeat=3))
def norm(a):return tuple(rem(v,p) if v>=0 else v%p for v in a)
def add(a,b):return norm([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def neg(a):return norm([-v for v in a])
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return norm(c)
def ev(q,z):
    v=0
    for c in reversed(q):v=rem(v*z+c,p)
    return v
ONE=(1,);ZERO=(0,)
def prod(ps):
    x=ONE
    for a in ps:x=mul(x,a)
    return x
def weights(v,q,A):
    I=tuple(e for e in inc[v] if e in A)
    return prod(add(ONE,neg(prod(A[e] if b else add(ONE,neg(A[e])) for e,b in zip(I,bits)))) for bits in product((0,1),repeat=len(I)) if (sum(bits)+q)%2!=charge[v])
def contract(A):
    remedges=[e for i,e in enumerate(edges) if i not in A]
    blocks=[{v} for v in range(V)]
    for u,v in remedges:
        a=next(c for c in blocks if u in c);b=next(c for c in blocks if v in c)
        if a is not b:blocks.remove(a);blocks.remove(b);blocks.append(a|b)
    inv2=(p+1)//2
    fac=pow(2,len(remedges)-V+len(blocks),p)
    E=[]
    for B in blocks:
        W=[(weights(v,0,A),weights(v,1,A)) for v in sorted(B)]
        E.append(mul((inv2,),add(prod(add(x,y) for x,y in W),prod(add(x,neg(y)) for x,y in W))))
    return mul((fac,),prod(E))
@lru_cache(None)
def response(hist):
    A={i:(v,) for i,v in enumerate(hist)}
    A[len(hist)]=(0,1)
    q=contract(A)
    assert all(v==0 for v in q[5:])
    return q[:5]
def literal(a):
    ans=1
    for C in clauses:
        bad=1
        for e,pos in C:bad=bad*((1-a[e]) if pos else a[e])%p
        ans=ans*(1-bad)%p
    return ans
assert contract({})==(0,)
seeds=checks=0
for seed in product(range(16),repeat=3):
    a=tuple(rem(v,p) for v in seed)
    cur=0
    for i,z in enumerate(a):
        q=response(a[:i]);assert (ev(q,0)+ev(q,1))%p==cur
        cur=ev(q,z);checks+=1
    assert cur==literal(a);seeds+=1
print('all physical seeds',seeds,'exact recurrence gates',checks,'native Boolean Val checks',8,'distinct histories',response.cache_info().currsize)
