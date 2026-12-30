"""Actual old native raw SAT plus finite static sum-check trie forgery.
Literal challenge trees fixed independently of prover messages."""
from pathlib import Path
from random import Random
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
rng=Random(2606)

def cnf(c):return bytes(Q.mark(N.encode_formula(c)))
def wit(x):return bytes(Q.mark(x))

def solve(rows,ys,p):
    """Exact Gaussian elimination with three coefficients."""
    M=[[x%p for x in r]+[y%p] for r,y in zip(rows,ys)]
    r=0;piv=[]
    for j in range(3):
        i=next((i for i in range(r,len(M)) if M[i][j]),None)
        if i is None:continue
        M[r],M[i]=M[i],M[r]
        v=pow(M[r][j],-1,p);M[r]=[x*v%p for x in M[r]]
        for i in range(len(M)):
            if i!=r:
                v=M[i][j];M[i]=[(x-v*y)%p for x,y in zip(M[i],M[r])]
        piv.append(j);r+=1
    if any(not any(row[:3]) and row[3] for row in M):return None
    v=[0,0,0]
    for i,j in enumerate(piv):v[j]=M[i][3]
    assert all(sum(x*y for x,y in zip(row,v))%p==rhs%p for row,rhs in zip(rows,ys))
    return tuple(v)

def ev(a,r,p):return (a[0]+a[1]*r+a[2]*r*r)%p
def es(a,p):return (2*a[0]+a[1]+a[2])%p

class Trie:
    def __init__(self,paths,depth=0):
        self.depth=depth
        self.children={r:Trie([path[1:] for path in paths if path[0]==r],depth+1)
                       for r in set(path[0] for path in paths if path)}
        self.forced=False
    def classify(self,p):
        if not self.children:
            self.forced=True;return 1
        leaves=sum(c.classify(p) for c in self.children.values())
        req=[(1,r,r*r) for r,c in self.children.items() if c.forced]
        self.unit=solve([(2,1,1)]+req,[1]+[0]*len(req),p)
        self.forced=self.unit is None
        if self.forced:assert sum(c.forced for c in self.children.values())>=2
        return leaves
    def emit(self,e,truth,p):
        if not self.children:
            assert e%p==0
            return 1
        assert not self.forced or e%p==0
        err=(0,0,0) if not e%p else tuple(x*e%p for x in self.unit)
        self.poly=(err[0],err[1],(err[2]+truth)%p)
        assert es(self.poly,p)==(truth+e)%p
        return sum(c.emit(ev(err,r,p),truth*r*r%p,p) for r,c in self.children.items())
    def verify(self,target,truth,p):
        if not self.children:
            assert target==truth;return 0
        assert es(self.poly,p)==target
        return 1+sum(c.verify(ev(self.poly,r,p),truth*r*r%p,p) for r,c in self.children.items())

fieldchecks=nodes=leaves=0
for p in (2,3,5,7,11):
    for r in range(p):
        for e in range(p):
            a=solve([(2,1,1),(1,r,r*r)],[e,0],p)
            assert a is not None;fieldchecks+=1
    for n in range(1,8):
        raw=cnf([[(i,1)] for i in range(n) for _ in range(2)])
        assert Q.val(raw,wit([1]*n))
        # actual marked verifier enforces unique witness
        assert sum(bool(Q.val(raw,wit(w))) for w in product((0,1),repeat=n))==1
        T=Trie(list(product((0,1),repeat=n)))
        assert T.classify(p)==1<<n and T.forced
        for _ in range(20):
            k=rng.randrange(1,1<<n)
            paths=[tuple(rng.randrange(p) for _ in range(n)) for j in range(k)]
            T=Trie(paths)
            l=T.classify(p);assert l<1<<n and not T.forced
            leaves+=T.emit((-1)%p,1,p)
            nodes+=T.verify(0,1,p)
print("arbitrary one-point interpolation checks",fieldchecks)
print("static shared-message forged tries",5*7*20,"nodes",nodes,"verified complete leaves",leaves)
print("full binary challenge trees force true claim",35)

# Actual hash restriction CNFs. Every original assignment has unique
# deterministic XOR gate valuation; hash-zero restrictions preserve counts.
def hash_formula(F,n,rows,b):
    cs=[list(cl) for cl in F];gates=[]
    for mask,bit in zip(rows,b):
        js=[i for i in range(n) if mask>>i&1]
        if not js:
            if bit:cs.append([])
            continue
        u=js[0]
        for v in js[1:]:
            z=n+len(gates);gates.append((u,v,z))
            for a,h,c in product((0,1),repeat=3):
                if c!=a^h:cs.append([(u,1-a),(v,1-h),(z,1-c)])
            u=z
        cs.append([(u,bit)])
    return cs,gates

def complete(x,gates):
    w=list(x)
    for u,v,z in gates:
        assert z==len(w);w.append(w[u]^w[v])
    return w

native=wrongaux=splitchecks=0
for n in range(1,6):
    F=[[(n-1,1),(n-1,0)]] # name bound paid
    for _ in range(n):
        F.append([(rng.randrange(n),rng.randrange(2)) for i in range(3)])
    f=cnf(F)
    for _ in range(24):
        k=rng.randrange(1,n+3)
        rows=[rng.randrange(1<<n) for j in range(k)]
        b=[rng.randrange(2) for j in rows]
        H,gates=hash_formula(F,n,rows,b);h=cnf(H)
        hits=[]
        for a in product((0,1),repeat=n):
            ai=sum(v<<i for i,v in enumerate(a))
            expected=bool(Q.val(f,wit(a))) and all((mask&ai).bit_count()%2==v for mask,v in zip(rows,b))
            w=complete(a,gates)
            assert bool(Q.val(h,wit(w)))==expected;native+=1
            if expected:
                hits.append(a)
                if gates:
                    bad=w.copy();bad[n]^=1
                    assert not Q.val(h,wit(bad));wrongaux+=1
        for p in (2,3,5):
            if len(hits)%p==0:continue
            a=list(hits)
            out=[]
            for j in range(n):
                parts=[[x for x in a if x[j]==bit] for bit in (0,1)]
                assert (len(parts[0])+len(parts[1]))%p==len(a)%p
                bit=next(bit for bit in (0,1) if len(parts[bit])%p!=0)
                a=parts[bit];out.append(bit);splitchecks+=1
            assert a==[tuple(out)] and Q.val(h,wit(complete(out,gates)))
print("literal hash witness projection checks",native,"incorrect auxiliaries rejected",wrongaux)
print("nonzero modular count prefix extraction checks",splitchecks)
# Raw product contradicted unit gives nonzero even at all powers in odd primes.
for p in (3,5,7,11,13):
    a=(2*(1-2))%p
    assert a!=0
    assert all(pow(a,q,p)!=0 for q in range(1,65))
print("odd-prime contradictory raw-product power checks",5*64)

# Stronger: a single integer-coefficient receipt satisfies EVERY prime-power
# reduction of compatible integer challenge labels. No field division.
def iev(a,r):return a[0]+a[1]*r+a[2]*r*r
def ies(a):return 2*a[0]+a[1]+a[2]
def conservative(T):
    if not T.children:
        T.force=True;return 1
    count=sum(conservative(c) for c in T.children.values())
    T.force=sum(c.force for c in T.children.values())>=2
    return count
def int_emit(T,e,truth):
    if not T.children:assert e==0;return
    rs=[r for r,c in T.children.items() if c.force]
    if e==0:err=(0,0,0)
    elif not rs:err=(0,e,0)
    else:
        assert len(rs)==1
        r=rs[0];err=(e*r,-e*(2*r+1),2*e)
    T.poly=(err[0],err[1],err[2]+truth)
    assert ies(T.poly)==truth+e
    for r,c in T.children.items():int_emit(c,iev(err,r),truth*r*r)
def verify_integer(T,target,true,modulus=None):
    if modulus is not None:target%=modulus;true%=modulus
    if not T.children:assert target==true;return 1
    val=ies(T.poly)
    assert (val if modulus is None else val%modulus)==target
    return sum(verify_integer(c,iev(T.poly,r),true*r*r,modulus)
               for r,c in T.children.items())
inttries=intleaves=modleaves=0
for n in range(1,9):
    for _ in range(25):
        paths=[tuple(rng.randrange(-10,11) for _ in range(n))
               for j in range(rng.randrange(1,1<<n))]
        T=Trie(paths)
        l=conservative(T);assert l<1<<n and not T.force
        int_emit(T,-1,1)
        intleaves+=verify_integer(T,0,1);inttries+=1
        for M in (2,4,8,16,3,9,27,5,25,100,840):
            modleaves+=verify_integer(T,0,1,M)
print("same integer shared receipt tries",inttries,"exact integer complete leaves",intleaves,
      "derived prime-power/composite modular complete leaves",modleaves)
