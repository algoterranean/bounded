"""Exact affine-extension canonicalization and sparse-flat counting.
The final witnesses use the actual historical marked raw CNF verifier.
No brute force in the selector itself; small cases are checked exhaustively."""
from itertools import product, combinations
from pathlib import Path
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C2009_C2016/G2012"))
import outer as Q

# Equations: integer bit-mask of coefficients, rhs 0/1.
def rref(rows,n,order=None):
    a=[(int(m),int(b)) for m,b in rows]
    p=0;piv=[]
    for i in range(n) if order is None else order:
        j=next((j for j in range(p,len(a)) if a[j][0]>>i&1),None)
        if j is None:continue
        a[p],a[j]=a[j],a[p];m,b=a[p]
        for j in range(len(a)):
            if j!=p and a[j][0]>>i&1:a[j]=(a[j][0]^m,a[j][1]^b)
        piv.append(i);p+=1
    if any(not m and b for m,b in a):return None,()
    return tuple(a[:p]),tuple(piv)

def projection(rows,n,h):
    rr,piv=rref(rows,n+h,tuple(range(n,n+h))+tuple(range(n)))
    if rr is None:return None,()
    return rref([(m,b) for m,b in rr if m>>n==0],n)

def dot(m,x):return (m&x).bit_count()&1

def solve(rr,piv,n,freeword=0):
    free=[i for i in range(n) if i not in set(piv)]
    x=sum(((freeword>>j)&1)<<i for j,i in enumerate(free))
    for (m,b),i in zip(rr,piv):
        x|=(b^dot(m,x))<<i
    assert all(dot(m,x)==b for m,b in rr)
    return x

def parametrize(rr,piv,n):
    d=n-len(piv);x0=solve(rr,piv,n,0)
    U=[solve(rr,piv,n,1<<j)^x0 for j in range(d)]
    forms=[(sum(((u>>i)&1)<<j for j,u in enumerate(U)),(x0>>i)&1) for i in range(n)]
    return d,forms

def flats(clauses,forms,d):
    S=[]
    for c in clauses:
        # literal x_i if sig=1, not x_i if sig=0; its false value is 1-sig.
        rows=[(forms[i][0],forms[i][1]^1^sig) for i,sig in c]
        rr,_=rref(rows,d)
        if rr is not None:S.append(rr)
    S=sorted(set(S))
    # Every equation of B lies in affine row span of A iff adjoining B
    # leaves A's canonical RREF unchanged (A is consistent).
    def contains(B,A):
        return rref(A+B,d)[0]==A
    return tuple(A for A in S if not any(A!=B and contains(B,A) for B in S))

def count_eq(rows,d):
    basis={}
    for m,b in rows:
        while m:
            pivot=m&-m
            if pivot not in basis:
                basis[pivot]=(m,b);break
            mm,bb=basis[pivot];m^=mm;b^=bb
        else:
            if b:return 0
    return 1<<(d-len(basis))

def clique_table(S,d):
    N=len(S);adj=[set() for _ in S]
    for i,j in combinations(range(N),2):
        if count_eq(S[i]+S[j],d):
            adj[i].add(j);adj[j].add(i)
    active=set(range(N));order=[];k=0;cliques=[]
    while active:
        i=min(active,key=lambda v:(len(adj[v]&active),v))
        active.remove(i);later=sorted(adj[i]&active);k=max(k,len(later))
        for mask in range(1<<len(later)):
            J=[later[j] for j in range(len(later)) if mask>>j&1]
            if all(v in adj[u] for u,v in combinations(J,2)):
                cliques.append(tuple([i]+J))
        order.append(i)
    assert len(cliques)<=N*(1<<k)
    return cliques,k,order

def allowed_count(S,d,cliques,prefix=()):
    rows=tuple((1<<i,b) for i,b in enumerate(prefix))
    union=sum(((-1)**(len(J)+1))*count_eq(rows+tuple(r for i in J for r in S[i]),d) for J in cliques)
    out=(1<<(d-len(prefix)))-union
    assert 0<=out<=1<<(d-len(prefix))
    return out

def select(S,d,cliques):
    if not allowed_count(S,d,cliques):return None
    pref=()
    for _ in range(d):
        pref=pref+(0 if allowed_count(S,d,cliques,pref+(0,)) else 1,)
        assert allowed_count(S,d,cliques,pref)
    return sum(b<<j for j,b in enumerate(pref))

def expectation_select(S,d):
    def cost(pref):
        rows=tuple((1<<i,b) for i,b in enumerate(pref))
        return sum(count_eq(rows+F,d) for F in S)
    if cost(()) >= 1<<d:return None
    pref=()
    for _ in range(d):
        a,b=pref+(0,),pref+(1,)
        pref=a if cost(a)<=cost(b) else b
        assert cost(pref)<(1<<(d-len(pref)))
    return sum(b<<i for i,b in enumerate(pref))

def eval_cnf(C,x):
    return all(any((x>>i&1)==sig for i,sig in c) for c in C)

# Literal CNF affine-gadget compiler (x/y original bits, gates appended).
# Actual raw equality can be checked against this deterministic serialization.
def raw_compile(C,rows,n,h):
    F=list(C);k=n+h;gates=[]
    for mask,rhs in rows:
        vs=[i for i in range(n+h) if mask>>i&1]
        if not vs:
            if rhs:F.append(())
            continue
        a=vs[0]
        for b in vs[1:]:
            z=k;k+=1;gates.append((z,a,b))
            for av,bv,zv in product((0,1),repeat=3):
                if zv!=(av^bv):F.append(((a,1-av),(b,1-bv),(z,1-zv)))
            a=z
        F.append(((a,rhs),))
    if k:F.append(((k-1,0),(k-1,1)))
    raw=bytes(Q.mark(Q.N.encode_formula(tuple(F))))
    return raw,k,gates

def lift(C,rows,n,h,rr,piv,z):
    x=solve(rr,piv,n,z)
    assert eval_cnf(C,x)
    yr,yp=rref([(m>>n,b^dot(m&((1<<n)-1),x)) for m,b in rows],h)
    assert yr is not None
    y=solve(yr,yp,h)
    full=x|(y<<n)
    raw,k,gates=raw_compile(C,rows,n,h)
    assert all(dot(m,full)==b for m,b in rows)
    for z,a,b in gates:full|=(((full>>a)^(full>>b))&1)<<z
    assert Q.val(raw,bytes(Q.mark(tuple(full>>j&1 for j in range(k)))))
    return full,raw,k

rng=random.Random(2514);projections=counts=prefixes=wits=expect=groups=0
for _ in range(180):
    n=rng.randrange(1,7);h=rng.randrange(0,4)
    rows=[(rng.randrange(1<<(n+h)),rng.getrandbits(1)) for _ in range(rng.randrange(0,8))]
    C=[tuple((j,rng.getrandbits(1)) for j in rng.sample(range(n),rng.randrange(1,min(4,n)+1))) for _ in range(rng.randrange(0,7))]
    rr,piv=projection(rows,n,h)
    actual={x for x in range(1<<n) if any(all(dot(m,x|(y<<n))==b for m,b in rows) for y in range(1<<h))}
    if rr is None:
        assert not actual;projections+=1;continue
    d,forms=parametrize(rr,piv,n);xs={solve(rr,piv,n,z) for z in range(1<<d)}
    assert xs==actual;projections+=1
    S=flats(C,forms,d);cliques,k,_=clique_table(S,d)
    wanted=[z for z in range(1<<d) if eval_cnf(C,solve(rr,piv,n,z))]
    assert allowed_count(S,d,cliques)==len(wanted);counts+=1
    for depth in range(d+1):
        for pref in product((0,1),repeat=depth):
            num=sum(all(z>>i&1==b for i,b in enumerate(pref)) for z in wanted)
            assert allowed_count(S,d,cliques,pref)==num;prefixes+=1
    z=select(S,d,cliques);assert (z is None)==(not wanted)
    if z is not None:
        assert z in wanted;lift(C,rows,n,h,rr,piv,z);wits+=1
    z=expectation_select(S,d)
    if z is not None:
        assert z in wanted;lift(C,rows,n,h,rr,piv,z);expect+=1

# Different literal core CNFs and auxiliary constraints with common z key.
# Each x consists of transformed copies 0..d-1 followed by original z, so
# first coordinates pivot and canonical remaining z is the same across rows.
d=4;keys=[];family=[]
base=[((0,1),(1,0)),((2,1),(3,1))]
for t in range(24):
    flips=[rng.getrandbits(1) for _ in range(d)]
    n=2*d;h=1+t%4
    rows=[((1<<i)|(1<<(d+i)),flips[i]) for i in range(d)]
    rows += [((1<<(n+i))|(1<<(d+(i%d))),i&1) for i in range(h)]
    C=[tuple((i,sig^flips[i]) for i,sig in c) for c in base]
    rr,piv=projection(rows,n,h);assert rr is not None
    dd,forms=parametrize(rr,piv,n);S=flats(C,forms,dd);keys.append((dd,S))
    family.append((C,rows,n,h,rr,piv))
assert len(set(keys))==1
for z in range(1<<d):
    if not eval_cnf(base,z):continue
    # Actual source assignment -> canonical free coordinate -> target lifts.
    C,rows,n,h,rr,piv=family[0];full,_,_=lift(C,rows,n,h,rr,piv,z)
    free=[i for i in range(n) if i not in set(piv)]
    decoded=sum(((full>>i)&1)<<j for j,i in enumerate(free));assert decoded==z
    for inst in family:
        lift(*inst,decoded);groups+=1

# Huge ambient free dimension, two incompatible rank-one flats cover all:
# only singleton cliques, exact count zero without enumerating 2^256 words.
S=(((1,0),),((1,1),));cliques,k,_=clique_table(S,256)
assert k==0 and len(cliques)==2 and allowed_count(S,256,cliques)==0
# Large free dimension SAT via sparse forbidden flats: different fixed
# prefix patterns, disjoint sets; choose a missing prefix.
S=tuple(tuple((1<<i,(j>>i)&1) for i in range(5)) for j in range(31))
cliques,k,_=clique_table(S,256)
assert k==0 and allowed_count(S,256,cliques)==1<<251
z=select(S,256,cliques);assert z is not None and z&31==31
print(f"PASS projection {projections}, count {counts}, prefix {prefixes}, actual raw witness {wits}, expectation witnesses {expect}, actual grouped transport {groups}; two 256-bit sparse-overlap exact examples")
# Actual large affine-extended CNF: five core copy bits encode dense
# disjoint parities of 256 free variables; 31 clauses forbid all patterns
# but 11111. The affine flats are pairwise disjoint despite dense equations.
d=256;n=d+5;h=2
rows=[((1<<i)|sum(1<<(5+j) for j in range(i,d,5)),1 if i%2 else 0) for i in range(5)]
rows += [((1<<(n+i))|(1<<(5+i)),i) for i in range(h)]
C=[tuple((i,1-((j>>i)&1)) for i in range(5)) for j in range(31)]
rr,piv=projection(rows,n,h);dd,forms=parametrize(rr,piv,n);assert dd==d
S=flats(C,forms,dd);cliques,k,_=clique_table(S,dd);assert k==0
assert allowed_count(S,dd,cliques)==1<<251
z=select(S,dd,cliques);assert z is not None
_,raw,kbits=lift(C,rows,n,h,rr,piv,z)
print(f"PASS actual 256-free-bit dense-affine CNF: {len(raw)} raw bytes, {kbits} witness bits, 31 disjoint forbidden flats, exact count 2^251.")
