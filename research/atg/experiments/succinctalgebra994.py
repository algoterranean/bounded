"""Finite controls for Z994: sparse multiplication, exhaustive proper ideals, flat residue fields."""
from itertools import product
q=5

def add(a,b): return tuple((x+y)%q for x,y in zip(a,b))
def neg(a): return tuple(-x%q for x in a)
def scale(c,a): return tuple(c*x%q for x in a)
def zero(d): return (0,)*d
def basis(d): return [tuple(int(i==j) for i in range(d)) for j in range(d)]
def span(rows,d):
    S={zero(d)}
    for v in rows: S={add(x,scale(c,v)) for x in S for c in range(q)}
    return frozenset(S)
def power(a,n,one,mul):
    out=one
    while n:
        if n&1: out=mul(out,a)
        a=mul(a,a);n//=2
    return out

def test_ring(k):
    # F5[T]/(T²−k), k=0 nonreduced, k=1 split, k=2 field.
    d=2; E=basis(d); allv=list(product(range(q),repeat=d))
    def mul(a,b): return ((a[0]*b[0]+k*a[1]*b[1])%q,(a[0]*b[1]+a[1]*b[0])%q)
    ideals=set()
    for r in product(allv,repeat=d):
        W=span(r,d)
        if len(W)==q**d: continue
        if all(mul(e,v) in W for e,v in product(E,W)): ideals.add(W)
    I=max(ideals,key=len)
    def pi(v): return min(add(v,i) for i in I)
    K=sorted(set(map(pi,allv))); z=pi(zero(d)); one=pi(E[0])
    def kmul(a,b):return pi(mul(a,b))
    def kadd(a,b):return pi(add(a,b))
    assert all(any(kmul(a,b)==one for b in K) for a in K if a!=z)
    Q=len(K); g=next(a for a in K if a!=z and len({power(a,i,one,kmul) for i in range(Q-1)})==Q-1)
    powers=[one]; e=0
    while True:
        nxt=power(g,len(powers),one,kmul)
        S={fold(c,powers,z,kadd,pi) for c in product(range(q),repeat=len(powers))}
        if nxt in S:
            e=len(powers); coeff=next(c for c in product(range(q),repeat=e) if fold(c,powers,z,kadd,pi)==nxt);break
        powers.append(nxt)
    assert Q==q**e and len(S)==Q
    assert power(g,Q,one,kmul)==g
    for j in range(1,e//2+1):
        h=kadd(power(g,q**j,one,kmul),pi(neg(g)))
        assert h!=z
        assert any(kmul(h,a)==one for a in K)
    print(f"k={k}: proper ideals={len(ideals)}, max ideal cardinality={len(I)}, residue degree={e}, f coefficients={tuple(-c%q for c in coeff)+(1,)}")
    return e

def fold(c,v,z,add,pi):
    a=z
    for x,y in zip(c,v): a=add(a,pi(scale(x,y)))
    return a
assert [test_ring(k) for k in [0,1,2]]==[1,1,2]
checks=0
for N in range(1,7):
    M=1<<N
    def p(i,j):
        return pow(2,(i+j)//M,q),(i+j)%M
    for i,j,k in product(range(M),repeat=3):
        c,l=p(i,j);d,m=p(l,k);e,r=p(j,k);f,s=p(i,r)
        assert (c*d%q,m)==(e*f%q,s); checks+=1
    assert all(p(1<<i,1<<i)==(1,1<<(i+1)) for i in range(N-1))
    assert p(M//2,M//2)==(2,0)
print(f"PASS 3 finite-algebra residue fields; {checks} succinct associativity triples")
