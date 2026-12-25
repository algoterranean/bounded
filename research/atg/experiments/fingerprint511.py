"""Finite multiset/matrix combinatorics controls for Cycle 511."""
from itertools import product
from math import comb,prod
from fractions import Fraction
from collections import Counter
def compositions(n,k):
    if k==1:yield (n,);return
    for i in range(n+1):
        for tail in compositions(n-i,k-1):yield (i,)+tail
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def rank(rows):
    b={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in b:b[j]=x;break
            x^=b[j]
    return len(b)
def cplus(s,k):
    if s==k==0:return 1
    return comb(s-1,k-1) if s>=k>=1 else 0
def formula(K,m,p,q):
    total=0
    for a in range(min(p,m-q)+1):
        for b in range(min(q,m-p)+1):
            if a-b!=p-q:continue
            for u in range(K+1):
                for v in range(K-u+1):
                    total+=comb(K,u)*comb(K-u,v)*cplus(a,u)*cplus(b,v)
    return total
cuts=0;largecross=0;ratios=0
for K in range(1,5):
    for m in range(0,5):
        # Exact deterministic integer evaluation of products of (B+a).
        # Base B exceeds all polynomial coefficients at full degree m, since
        # their sum is product(1+a) <= K^m.
        B=K**m+1;f=[B+a for a in range(K)]
        def fp(v):return prod(x**k for x,k in zip(f,v))
        assert len({fp(v) for v in compositions(m,K)})==comb(K+m-1,m)
        for p in range(m+1):
            for q in range(m+1):
                left=[(a,b,sub(a,b)) for a,b in product(compositions(p,K),compositions(q,K))]
                right=[(a,b,sub(a,b)) for a,b in product(compositions(m-p,K),compositions(m-q,K))]
                common={d for a,b,d in left}&{neg(d) for a,b,d in right}
                expected=formula(K,m,p,q)
                assert len(common)==expected
                # Compute actual 0/1 rank for every one of these small cuts.
                masks={d:sum(1<<j for j,(_,_,e) in enumerate(right) if d==neg(e)) for d in {x[2] for x in left}}
                assert rank(masks[d] for _,_,d in left)==expected
                # Feasible ratios are collision-free even if p+q > m.
                mp={}
                for a,b,d in left:
                    if d not in common:continue
                    value=Fraction(fp(a),fp(b));ratios+=1
                    if value in mp:assert mp[value]==d
                    else:mp[value]=d
                assert len(mp)==expected
                cuts+=1
                largecross+=p+q>m
print(f"passed {cuts} exact signed-imbalance matrix/count cuts, including {largecross} p+q>m cuts, {ratios} feasible product-ratio checks")
def signature(seq,b):
    ids={};out=[]
    for val in seq:
        if val<b:out.append(('shared',val))
        else:out.append(('private',ids.setdefault(val,len(ids))))
    return tuple(out)
orbits=0
for K,b,r in [(4,0,4),(5,2,3),(3,1,4),(2,0,4)]:
    assignments=list(product(range(K),repeat=r))
    sig=[signature(s,b) for s in assignments]
    # An identity-bearing record list is (identity i,color s_i): equality
    # of multisets is exact tuple equality, so its matrix is identity.
    literal_rank=rank(1<<i for i in range(len(assignments)))
    unique=set(sig)
    masks={s:sum(1<<j for j,t in enumerate(sig) if t==s) for s in unique}
    orbit_rank=rank(masks[s] for s in sig)
    counts=Counter(sig)
    for s,k in counts.items():
        p=len({x for typ,x in s if typ=='private'})
        assert k==prod(K-b-j for j in range(p))
    assert literal_rank==K**r and orbit_rank==len(unique)
    print(f"palette {K}, anchors {b}, occurrences {r}: literal rank {literal_rank}, orbit rank {orbit_rank}")
    orbits+=1
# Toy constructor-tier partition constraints: each tier's equality pattern
# repeats the same underlying base partition with no cross-tier equalities.
def parts(n):
    def go(p):
        if len(p)==n:yield tuple(p);return
        for x in range(max(p,default=-1)+2):yield from go(p+[x])
    yield from go([])
base=list(parts(4))
# 15 tiers correspond to 15 distinct binary words of depth <=3; no claim
# about realization in an arbitrary term stage is made by this control.
derived=[tuple((tag,v) for tag in range(15) for v in p) for p in base]
assert len(set(derived))==15 and all(len(v)==60 for v in derived)
M=[sum(1<<j for j,w in enumerate(derived) if y==w) for y in derived]
assert rank(M)==15
print("passed 4 palette orbit/multiplicity controls and 60-occurrence tiered partition signature rank15 control")
