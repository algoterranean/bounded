from itertools import product
from fractions import Fraction
from random import Random
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark
R=Random(1599)

def val_p(x,p,h):
    if x==0:return h
    v=0
    while x%p==0: v+=1;x//=p
    return v

def eval_bool(cs,x,q):
    return sum(c for s,c in cs.items() if s&x==s)%q
lead=outside=small=0
for p,h in [(2,1),(2,3),(3,2),(5,3)]:
  q=p**h
  for m in range(1,8):
    for _ in range(35):
      v=R.randrange(h);D=R.randrange(m+1)
      cs={s:(R.randrange(q//(p**min(h,v+1)))*p**min(h,v+1))%q for s in range(1<<m)}
      low=[s for s in cs if s.bit_count()<=D]
      for s in low:
        if R.randrange(4)==0: cs[s]=(p**v)*R.randrange(q//p**v)
      s0=R.choice(low);cs[s0]=p**v*R.randrange(1,p)
      exactv=min(val_p(c,p,h) for c in cs.values())
      assert exactv==v
      gs={s:(c//(p**v))%p for s,c in cs.items()}
      S=max((s for s,c in gs.items() if c),key=int.bit_count)
      deg=S.bit_count()
      hits=[x for x in range(1<<m) if eval_bool(gs,x,p)]
      assert len(hits)>=1<<(m-deg)
      assert all(eval_bool(cs,x,q) for x in hits)
      # Max-degree monomial gives nonzero point in every outside-bit fiber.
      outs=[x for x in range(1<<m) if not x&S]
      assert {x&~S for x in hits}==set(outs)
      outside+=len(outs)
      # Any nonzero support coefficient, zero outside it, yields a hit.
      assert any(eval_bool(gs,x,p) for x in range(1<<m) if x&s0==x)
      small+=1;lead+=1

def grid_eval(cs,x,p):
    return sum(c*prod_mod(x,s,p) for s,c in cs.items())%p
def prod_mod(x,s,p):
    a=1
    for v,k in zip(x,s):a=a*pow(v,k,p)%p
    return a
grids=0
for p in (2,3,5,7):
  for m in (1,2,3):
    for _ in range(60):
      exps=list(product(range(p),repeat=m))
      cs={s:R.randrange(p) for s in R.sample(exps,min(12,len(exps)))}
      cs[R.choice(exps)]=R.randrange(1,p)
      d=max(s for s,c in cs.items() if c)
      hits=sum(grid_eval(cs,x,p)!=0 for x in product(range(p),repeat=m))
      lb=1
      for a in d:lb*=p-a
      assert hits>=lb
      grids+=1

# Every nonzero slice degree bounded by its actual reduced finite interpolation.
def deg2(v):
    return 0 if v[0]==v[1] else 1
def deg3(v):
    for d in range(3):
        for cs in product(range(3),repeat=d+1):
            if all(sum(c*pow(i,j,3) for j,c in enumerate(cs))%3==v[i] for i in range(3)):return d
    raise AssertionError(v)
mixed=0
for flat in product((0,1),repeat=6):
    if not any(flat):continue
    row=[flat[:3],flat[3:]]
    d2=max(deg2([row[i][j] for i in range(2)]) for j in range(3) if any(row[i][j] for i in range(2)))
    d3=max(deg3(r) for r in row if any(r))
    assert Fraction(sum(flat),6)>=Fraction(2-d2,2)*Fraction(3-d3,3)
    mixed+=1
# Actual raw circuit query for XOR-with-fixed-mask permutation (easy fixture, NOT OWP).
# Output bits y known; each raw x has exactly one preimage.
singleton=0
for n in range(1,9):
  for _ in range(15):
    mask=R.randrange(1<<n); y=R.randrange(1<<n); x=mask^y
    clauses=tuple(((i,(x>>i)&1),) for i in range(n));F=encode(clauses)
    assert width(parse(F))==n
    hits=[a for a in product((0,1),repeat=n) if verify(F,mark(a))]
    assert hits==[tuple((x>>i)&1 for i in range(n))]
    singleton+=1
print('fresh leading layer cases',lead,'outside fibers checked',outside,'explicit sparse coefficient recovery',small,
      'grid footprints',grids,'mixed block tables',mixed,'actual singleton raw fixtures',singleton)
from math import comb
menu=selector=0
for m in range(1,10):
    for d in range(min(m,4)+1):
        S=[x for x in range(1<<m) if x.bit_count()<=d]
        for t in S:
            if t.bit_count()==d:
                assert [x for x in S if x&t==t]==[t];menu+=1
    for b in range(1<<m):
        mod=1
        while mod<=m:mod*=2
        # Only exact b has zero Hamming distance residue.
        assert [x for x in range(1<<m) if (x^b).bit_count()%mod==0]==[b]
        selector+=1
print('fresh stored-menu unique fibers',menu,'one-affine precision selector fibers',selector)
