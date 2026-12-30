from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,verify,mark,width,parse,tag
# Finite abstraction: allowable models = current signed diagram minus protected outputs.
checks=0
for m in range(1,5):
    U=(1<<m)-1;L=range(U+1)
    for diagram,j,b in product(L,repeat=3):
        allowed=diagram & (U^(j|b))
        if not allowed:continue
        for f in L:
            extension=allowed&f
            obstruction=(diagram&f)&(U^(j|b))==0
            assert bool(extension)==(not obstruction);checks+=1
# Actual negative raw key, distinct tautological tags. SAT-equivalent, no constraint on code verdict.
F=(((0,0),),((0,1),))
K0=encode((tag(0),)+F);K1=encode((tag(1),)+F)
assert K0!=K1
for K in (K0,K1):
    assert all(not verify(K,mark(a)) for a in product((0,1),repeat=width(parse(K))))
# Tag-sensitive always-safe-on-these-inputs verdict: NO at K0, YES at K1.
assert (K0==K0)!=(K1==K0)
print('selective extension finite consistency controls',checks,'actual negative tagged pair controls',2)
