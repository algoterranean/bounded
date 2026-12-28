from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark
lits=tuple(product(range(2),(0,1)))
clauses=[(x,) for x in lits]+list(product(lits,repeat=2))
checks=pos=neg=0
for c,d in product(clauses,repeat=2):
    F=encode((c,d));ws=[mark(a) for a in product((0,1),repeat=width(parse(F))) if verify(F,mark(a))]
    sat=bool(ws);pos+=sat;neg+=not sat
    # Accepted negative impossible at actual positive under the hard-window theorem.
    for accepted_positive,accepted_negative in product((False,True),repeat=2):
        if accepted_positive and not sat:continue
        if accepted_negative and sat:continue
        yes=accepted_positive or not accepted_negative
        passes=(yes and sat) or (not yes and not sat)
        if not passes:assert yes and not sat and not accepted_positive and not accepted_negative
        if sat:assert yes and passes and verify(F,ws[0])
        checks+=1
# Earliest failure of repeated constant-sign query is fresh if it is YES+UNSAT.
fresh=0
for keys in product(range(3),repeat=4):
    for sats in product((False,True),repeat=3):
        seen=set()
        for k in keys:
            if not sats[k]:assert k not in seen;fresh+=1;break
            seen.add(k)
levin=0
for B in range(1,15):
    work=sum(2**l*(2**(B-l)-1) for l in range(B+1));assert work<=(B+1)*2**B;levin+=1
print('raw formulas',pos+neg,'positive',pos,'negative',neg,'safe branch checks',checks,'fresh failures',fresh,'Levin budget checks',levin)
