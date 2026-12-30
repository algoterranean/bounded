"""Actual Boolean polynomial source, parsimonious native raw compiler,
degree-deficiency arithmetic and actual native ER fiber-bound receipts."""
from pathlib import Path
from itertools import product,combinations
from random import Random
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"));import outer as Q
sys.path.insert(0,str(C/"C2537_C2544/R2537"))
from native_prefix import check_er_native,encode_proof,parse_raw
rng=Random(2638)

def fval(f,a):
    return sum(all(a[i] for i in S) for S in f)%2
def true_system(E,a):return all(not fval(f,a) for f in E)
def raw(F):return bytes(Q.mark(Q.N.encode_formula(F)))

class Compiler:
    def __init__(self,n):
        self.n=n;self.F=[];self.ops=[]
    def gate(self,k,*a):
        z=self.n;self.n+=1;self.ops.append((z,k,a))
        if k=='const':self.F.append([(z,a[0])])
        elif k=='and':
            x,y=a;self.F.extend([[(z,0),(x,1)],[(z,0),(y,1)],[(z,1),(x,0),(y,0)]])
        elif k=='xor':
            x,y=a;self.F.extend([[(x,1),(y,1),(z,0)],[(x,0),(y,0),(z,0)],[(x,1),(y,0),(z,1)],[(x,0),(y,1),(z,1)]])
        else:raise AssertionError(k)
        return z
    def pol(self,E,args):
        for f in E:
            terms=[]
            for S in f:
                if not S:terms.append(self.gate('const',1));continue
                t=args[S[0]]
                for i in S[1:]:t=self.gate('and',t,args[i])
                terms.append(t)
            if not terms:t=self.gate('const',0)
            else:
                t=terms[0]
                for x in terms[1:]:t=self.gate('xor',t,x)
            self.F.append([(t,0)])
    def finish(self):
        if self.n:self.F.append([(self.n-1,0),(self.n-1,1)])
        return raw(self.F)
    def extend(self,a):
        a=list(a)
        for z,k,args in self.ops:
            assert len(a)==z
            if k=='const':a.append(args[0])
            elif k=='xor':a.append(a[args[0]]^a[args[1]])
            elif k=='and':a.append(a[args[0]]&a[args[1]])
        return a

def source(E,n,r):
    c=Compiler(n+r);c.pol(E,list(range(n+r)));f=c.finish();return c,f
def collision(E,n,r,s):
    # y indices 0..r−1 shared; x blocks independent, gates unique.
    c=Compiler(r+(s+1)*n)
    for j in range(s+1):c.pol(E,list(range(r))+list(range(r+j*n,r+(j+1)*n)))
    for i,j in combinations(range(s+1),2):
        diff=[c.gate('xor',r+i*n+k,r+j*n+k) for k in range(n)]
        c.F.append([(d,1) for d in diff])
    return c,c.finish()

def degree(E,r):
    ds=[max([sum(i>=r for i in S) for S in f]+[0]) for f in E]
    return sum(ds),max([1]+ds)

def budget(E,n,r):
    b,d=degree(E,r)
    return max(0,(n-b+d-1)//d)

# Tiny independent variable elimination producer, using exactly the
# native resolution records; not a claimed general FP ER producer.
def resolution_proof(F):
    db=parse_raw(F);seen={cl:i for i,cl in enumerate(db)};active=set(db);rec=[]
    if frozenset() in seen:return encode_proof([],seen[frozenset()])
    while active:
        V=set(abs(i) for cl in active for i in cl)
        if not V:return encode_proof(rec,seen[frozenset()])
        p=min(V,key=lambda x:(sum(x in c for c in active)*sum(-x in c for c in active),x))
        pos=[cl for cl in active if p in cl and -p not in cl]
        neg=[cl for cl in active if -p in cl and p not in cl]
        nxt={cl for cl in active if p not in cl and -p not in cl}
        for a in sorted(pos,key=lambda c:tuple(sorted(c))):
            for b in sorted(neg,key=lambda c:tuple(sorted(c))):
                z=(a-{p})|(b-{-p})
                if any(-x in z for x in z):continue
                if z not in seen:
                    seen[z]=len(db)+len(rec)
                    rec.append(('s',seen[a],seen[b],p,sorted(z)))
                if not z:return encode_proof(rec,seen[z])
                nxt.add(z)
        active=nxt
    return None

def verify(F,E,n,r,s,G,p):
    # G explicitly pays copy count; reject before unbounded s allocation.
    if n<1 or r<0 or s<1 or s>len(G) or n+r>len(F):return False
    if any(i<0 or i>=n+r for f in E for S in f for i in S):return False
    # canonical monomial support; label/hidden degree count exact.
    if any(tuple(sorted(set(S)))!=S for f in E for S in f):return False
    if s.bit_length()>budget(E,n,r):return False # s<2^k
    if source(E,n,r)[1]!=F:return False
    if collision(E,n,r,s)[1]!=G:return False
    return check_er_native(G,p)

checks=fibers=divs=actual=bad=0
for n in range(1,7):
  for r in range(3):
    for _ in range(24):
        E=[]
        for j in range(rng.randrange(4)):
            f=[]
            for t in range(rng.randrange(5)):
                f.append(tuple(sorted(rng.sample(range(n+r),rng.randrange(min(3,n+r)+1)))))
            E.append(f)
        c,F=source(E,n,r);k=budget(E,n,r)
        for y in product((0,1),repeat=r):
            count=0
            for x in product((0,1),repeat=n):
                a=y+x;valid=true_system(E,a);count+=valid
                b=c.extend(a);assert bool(Q.val(F,Q.mark(b)))==valid;actual+=1
                if valid and c.ops:
                    b[rng.randrange(n+r,len(b))]^=1
                    assert not Q.val(F,Q.mark(b));bad+=1
            assert count%(1<<k)==0;fibers+=1;divs+=k>0
        # For sparse tiny systems, enumerate actual full collision-prefix combinations.
        if n<=2 and r<=1:
            s=1;c2,G=collision(E,n,r,s)
            for y in product((0,1),repeat=r):
                for x,z in product(list(product((0,1),repeat=n)),repeat=2):
                    a=y+x+z;valid=x!=z and true_system(E,y+x) and true_system(E,y+z)
                    assert bool(Q.val(G,Q.mark(c2.extend(a))))==valid;checks+=1
print("literal source extension checks",actual,"single-gate tamper rejection",bad,
      "exact fiber counts",fibers,"positive divisibility exponent",divs,
      "actual collision compiler comparisons",checks)

negatives=0;tamper=0;proofbits=0
fixtures=[
    # one hidden-independent impossible polynomial; degree excess gives all powers.
    ([((),)],2,0,2),
    # same nonlinear low-degree equation and its complement, all hidden vars used.
    ([((0,1),(2,),(3,),(4,)),((),(0,1),(2,),(3,),(4,))],5,0,1),
    # label-dependent contradiction with degree gap in hidden variables.
    ([((0,),(1,2),(3,)),((),(0,),(1,2),(3,))],5,1,1),
]
for E,n,r,s in fixtures:
    c,F=source(E,n,r);c2,G=collision(E,n,r,s);p=resolution_proof(G)
    assert p is not None and check_er_native(G,p)
    assert verify(F,E,n,r,s,G,p)
    negatives+=1;proofbits+=len(p)
    assert not verify(F,E,n,r,s+1,G,p);tamper+=1
    g=bytearray(G);g[-1]=0;assert not verify(F,E,n,r,s,bytes(g),p);tamper+=1
    p2=bytearray(p);p2[-1]=0;assert not verify(F,E,n,r,s,G,bytes(p2));tamper+=1
    f2=bytearray(F);f2[-1]=0;assert not verify(bytes(f2),E,n,r,s,G,p);tamper+=1
    print("accepted actual arithmetic negative receipt",n,r,s,"degree budget",budget(E,n,r),
          "raw bits",len(F),"collision bits",len(G),"native ER proof bits",len(p))
# A satisfiable degree-deficient source has at least 2^k completions
# per nonempty fiber; its actual collision formula is satisfiable and
# cannot be certified using ER soundness.
E=[((0,1),(2,))];n=4;r=0;s=1
c,F=source(E,n,r);c2,G=collision(E,n,r,s)
a=[0,0,0,0,0,0,0,1]
assert Q.val(G,Q.mark(c2.extend(a)))
print("actual accepted receipts",negatives,"tampered rejected",tamper,
      "total proof bits",proofbits,"positive-source actual collision witness PASS")
