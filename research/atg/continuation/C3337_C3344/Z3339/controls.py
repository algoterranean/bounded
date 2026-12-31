"""Internal-prefix recurrence controls on the actual historical physical raw."""
from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3321_C3328/Z3323'))
from controls import N,parse,width
# Nonempty valid formulas include unsat, unused lower-name positions, repeated names.
forms=[ [[(0,0)]], [[(0,1)]], [[(1,1)],[(1,0)]],
        [[(4,0),(1,1)],[(0,1),(2,0)]], [[(0,1)],[(3,1)]],
        [[(4,1),(4,0)]], [[(0,1)]]+[[]] ]
comp=packets=unsat_packets=units=0
for C in forms:
    F=N.encode_formula(C); cap=width(C)-1; assert cap>=0
    base=len(F)//3
    for p in product((0,1),repeat=cap+1):
        W=F
        for k in range(cap+2):
            assert parse(W)==C+[[(i,p[i])] for i in range(k)]
            assert width(parse(W))==cap+1
            assert base<=len(W)//3<=base+k*(cap+5)
            assert len(W)+3<=(len(F)+3)**3
            positive=False
            for a in product((0,1),repeat=cap+1):
                g=N.raw_verify(W,a)
                assert g==(N.raw_verify(F,a) and a[:k]==p[:k])
                positive|=g; comp+=1
            packets+=1; unsat_packets+=not positive
            if k<=cap:
                W+=N.encode_formula([[(k,p[k])]])
                units+=1
print("iterated actual prefix packets",packets,"unit emissions",units,
      "Val comparisons",comp,"UNSAT intermediate packets",unsat_packets)
