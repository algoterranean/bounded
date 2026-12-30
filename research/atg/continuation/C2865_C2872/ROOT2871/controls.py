"""Concrete universal clause-mask family: exact count at Boolean parameter prefix."""
from pathlib import Path
from itertools import combinations, product
import sys, random
g = Path(__file__).resolve().parents[2]/'C2857_C2864/G2860/controls.py'
# Reuse the actual historic prism, arithmetic evaluation, native raw and proof
# checker without rerunning the three old fixtures at import.
ns={'__file__':str(g),'__name__':'prism2860'}
exec(g.read_text().split('test(3,[(1,2,3)')[0],ns)
prism,canon,arith,sat,proof,V=(ns[k] for k in ['prism','canon','arith','sat','proof','V'])
ed,adj,T,D,U,blocks,order=prism(3)
clauses=[canon(tuple(a*s for a,s in zip(c,sgn)))
         for c in combinations(D,3) for sgn in product((-1,1),repeat=3)]
m=len(clauses); N=len(ed); n=len(D)
assert m==32 and n==4
def shift(x): return (abs(x)+m)*(1 if x>0 else -1)
UU=[canon(map(shift,c)) for c in U]
Gates=[canon((-j,*map(shift,c))) for j,c in enumerate(clauses,1)]
G=UU+Gates
# Reuse actual historical native RUP/ER→EF proof and checks.
raw=proof(UU,Gates,[i+m for i in order]+list(range(1,m+1)))
# A canonical order puts masks first, then a tree edge.
e=min(T)+m
rest=sorted(i+m for i in ed if i+m!=e)
p=67 # fixture field > count of original 4 chord bits, not full verifier prime
rng=random.Random(2871)
masks=[0,2**m-1,1,2,0xaaaaaaaa,0x55555555]+[rng.randrange(2**m) for _ in range(18)]
field_checks=val_checks=0
for mask in masks:
    a0={j:mask>>(j-1)&1 for j in range(1,m+1)}
    F=[c for j,c in enumerate(clauses,1) if a0[j]]
    expected=sum(sat(F,dict(zip(D,x))) for x in product((0,1),repeat=n))
    for z in (0,1,2,3,7):
        v=0
        for bits in product((0,1),repeat=N-1):
            a={**a0,**dict(zip(rest,bits)),e:z}
            v=(v+arith(G,a,p))%p
            if z in (0,1):
                # actual native Val: all masked combined formulas UNSAT,
                # despite varying the embedded count.
                assert not V.val(raw,V.mark(tuple(a[i] for i in range(1,m+N+1))))
                val_checks+=1
        assert v==z*(1-z)*expected%p
        if z==2: assert (v*pow(z*(1-z),-1,p))%p==expected
        field_checks+=1
print('mask variables',m,'edge variables',N,'distinct masks',len(masks),
      'exact field contractions',field_checks,'native Val checks',val_checks)
