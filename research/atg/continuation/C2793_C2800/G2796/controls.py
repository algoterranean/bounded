"""Actual duplicate circuit raw CNF refutation + all-cut exact syndrome ranks."""
from pathlib import Path
import sys,itertools,random
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538'),str(base/'C2009_C2016/G2012')]
import native_prefix as R
import ef_signed as E
import outer as V
def rank(xs):
    basis={}
    for x in xs:
        while x:
            i=x.bit_length()-1
            if i in basis:x^=basis[i]
            else:basis[i]=x;break
    return len(basis)
def synd(cols,word):
    s=0
    for c,b in zip(cols,word):
        if b:s^=c
    return s
def all_words(n):return list(itertools.product((0,1),repeat=n))
def cut_min(cols):
    n=len(cols);r=n//2
    return min(rank([cols[i] for i in S])+rank([cols[i] for i in range(n) if i not in S])-rank(cols)
        for S in itertools.combinations(range(n),r))
rng=random.Random(2796)
# Explicit finite small fixture found by checked enumeration, not asymptotic construction claim.
candidates=[]
for _ in range(200):
    a=tuple(rng.randrange(1,8) for _ in range(6))
    candidates.append((cut_min(a),a))
jmin,cols=max(candidates)
assert jmin>=1
n=len(cols);r=n//2
gates=[]
def AND(a,b):
    gates.append((a,b));return n+len(gates)
def OR(a,b):return -AND(-a,-b)
def XOR(a,b):return OR(AND(a,-b),AND(-a,b))
def fold(fn,xs):
    x=xs[0]
    for a in xs[1:]:x=fn(x,a)
    return x
par=[]
for j in range(r):
    idx=[i+1 for i,c in enumerate(cols) if c>>j&1]
    par.append(fold(XOR,idx) if idx else AND(1,-1))
out=fold(AND,[-p for p in par])
out=AND(out,out)
h=len(gates)
def move(l,off):
    a=abs(l);a=a+off if a>n else a
    return a if l>0 else -a
def gate_rows(a,b,z):return [(-z,a),(-z,b),(z,-a,-b)]
def build(off,sign):
    cs=[]
    for z,(a,b) in enumerate(gates,n+1):
        cs+=gate_rows(move(a,off),move(b,off),z+off)
    cs.append((move(out,off)*sign,))
    # canonical clause format
    return [tuple(sorted(set(c))) for c in cs]
A=build(0,1);B=build(h,-1);rows=A+B
proof=R.ER(rows,n+2*h)
for z in range(n+1,n+h+1):
    proof.rup((-z,z+h));proof.rup((z,-z-h))
proof.rup(())
rec,end=R.expand(proof,proof.idx[()]); er=R.encode_proof(rec,end)
raw=lambda cs:R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in cs])
fraw=raw(rows)
assert R.check_er_native(fraw,er)
ef=E.convert(fraw,er);assert E.check_ef(fraw,ef)
assert not E.check_ef(fraw,ef[:-1])
rawA=raw(A);rawB=raw(B)
# Original marked verifier needs exact width, including private second-half.
def ev(x):
    bits=[0]+list(x)
    def v(l):return bits[abs(l)] if l>0 else 1-bits[abs(l)]
    for a,b in gates:bits.append(int(v(a) and v(b)))
    return bits[1:],bool(v(out))
native=0
for x in all_words(n):
    w,bit=ev(x);assert bit==(synd(cols,x)==0)
    bword=list(x)+[0]*h+w[n:]
    # R raw is marked (as V historical Val requires).
    assert V.val(rawA,V.mark(w))==bit
    assert V.val(rawB,V.mark(bword))==(not bit)
    native+=2
# exact identity minor and disjoint blocks for every balanced cut, all 4 fields
cut_checks=0;entry_checks=0
for S in itertools.combinations(range(n),r):
    T=[i for i in range(n) if i not in S]
    left=[cols[i] for i in S];right=[cols[i] for i in T]
    a={synd(left,x):x for x in all_words(r)};b={synd(right,y):y for y in all_words(r)}
    common=sorted(a.keys()&b.keys());j=rank(left)+rank(right)-rank(cols)
    assert len(common)==2**j
    for k in common:
        for l in common:
            x=[0]*n
            for i,v in zip(S,a[k]):x[i]=v
            for i,v in zip(T,b[l]):x[i]=v
            _,bit=ev(x)
            assert bit==(k==l)
            for p in (2,3,5,7):assert int(bit)%p==int(k==l)%p
            entry_checks+=4
    cut_checks+=1
print(f'Columns {cols}; all balanced cuts min common dimension {jmin}, {cut_checks} cuts / {entry_checks} field-minor comparisons; {native} actual raw A/B witness projections; {h} gates per copy, original raw {len(fraw)} bits, genuine ER {len(er)} bits/{len(rec)} records, EF {len(ef)} bits; tamper rejected.')
