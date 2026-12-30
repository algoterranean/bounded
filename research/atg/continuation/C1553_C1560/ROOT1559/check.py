from itertools import product
from random import Random
from fractions import Fraction
from math import ceil, log2
R = Random(1559)
def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a
def modpoly(s):
    for f in range((1<<s)|1,1<<(s+1),2):
        if all(rem(f,g) for d in range(1,s//2+1) for g in range(1<<d,1<<(d+1))):
            return f
    raise AssertionError(s)
def mul(a,b,f,q):
    z=0
    while b:
        if b&1: z^=a
        b>>=1; a<<=1
        if a&q: a^=f
    return z
def hit_family(k,r):
    q=2
    while q<=max(1,(k-1)*(1<<r)): q*=2
    f=modpoly(q.bit_length()-1)
    out=[]
    for b in range(q):
        for a in range(q):
            p=a; h=0
            for j in range(k):
                h|=(p&1)<<j
                p=mul(p,b,f,q)
            out.append(h)
    return q,out
def rank(xs):
    basis={}
    for a in xs:
        while a:
            i=a.bit_length()-1
            if i in basis: a^=basis[i]
            else: basis[i]=a;break
    return len(basis)
def mat(xs,z):
    v=0
    for i,x in enumerate(xs):
        if z>>i&1: v^=x
    return v
def chart(A,C,d,k,w):
    im={mat(A,m) for m in range(1<<len(A))}
    return {b for b in range(1<<k) if mat(C,b)^d in im}
projs=0
for k in range(1,7):
  for _ in range(150):
    w=R.randrange(1,7); p=R.randrange(0,6)
    A=[R.randrange(1<<w) for _ in range(p)]
    C=[R.randrange(1<<w) for _ in range(k)]
    d=R.randrange(1<<w)
    hs=chart(A,C,d,k,w)
    codim=rank(A+C)-rank(A)
    assert bool(hs)==(rank(A+C+[d])==rank(A+C))
    if hs:
        assert len(hs)==1<<(k-codim)
        o=next(iter(hs))
        assert all(a^b^o in hs for a in hs for b in hs)
    projs+=1
bias=hits=pruning=0
for k in range(1,7):
  for c in range(0,min(k,3)+1):
    q,family=hit_family(k,c); H=set(family); labels=sorted(H-{0})
    assert labels
    for t in range(1,1<<k):
        imbalance=sum(1 if (t&v).bit_count()%2==0 else -1 for v in family)
        assert 0<=Fraction(imbalance,q*q)<=Fraction(k-1,q)<Fraction(1,1<<c)
        bias+=1
    for _ in range(50):
        rows=[]
        while len(rows)<c:
            a=R.randrange(1,1<<k)
            if rank(rows+[a])>len(rows):rows.append(a)
        def mv(v): return sum(((v&t).bit_count()%2)<<j for j,t in enumerate(rows))
        rhs=R.randrange(1<<c)
        assert len([b for b in range(1<<k) if mv(b)==rhs])==1<<(k-c)
        assert any(mv(v)==rhs for v in H)
        hits+=1
        # A hypothetical sound chart excludes actual OR vector.
        S={b for b in labels if R.randrange(2)}
        actual=0
        for b in S: actual|=b
        if mv(actual)==rhs: continue
        if rhs==0: assert S # zero chart hit: selected OR SAT
        else:
            v=next(b for b in labels if mv(b)==rhs)
            assert bool(S)==bool(S-{v}) # deletion preserves selected OR
        pruning+=1
print('projection',projs,'bias',bias,'affine hits',hits,'sound pruning',pruning)
