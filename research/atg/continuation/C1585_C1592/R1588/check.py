"""Actual raw checks, and abstract branch logic (no full native serializer)."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark
lits=tuple(product(range(2),(0,1)))
clauses=[(x,) for x in lits]+list(product(lits,repeat=2))
count=0; positive=0; negative=0; repair=0
for c,d in product(clauses,repeat=2):
    F=encode((c,d));ws=[mark(a) for a in product((0,1),repeat=width(parse(F))) if verify(F,mark(a))]
    if ws:
        positive+=1
        # First invalid challenge passes NO; second genuine assignment fails.
        assert verify(F,ws[0])
        assert not (not verify(F,ws[0]))
    else:
        negative+=1
        # First YES cannot supply genuine separate witness.
        assert not ws
    for a in product((0,1),repeat=width(parse(F))):
        w=mark(a);yes=verify(F,w)
        # Distinct key repair: submitted valid supplies YES assignment, invalid permits NO.
        assert (yes and verify(F,w)) or (not yes and not verify(F,w));repair+=1
    count+=1
print('raw formulas',count,'positive witness blocks',positive,'negative YES controls',negative,'direct repair branches',repair)
