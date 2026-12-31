"""Actual historical raw tautological padding with empty/malformed controls."""
from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3321_C3328/Z3323'))
from controls import N,parse,width
U=N.encode_formula([[(0,1),(0,0)]])
assert len(U)==24 and parse(U)==[[(0,1),(0,0)]]
def sat(F):
    C=parse(F)
    return C is not None and any(N.raw_verify(F,a) for a in product((0,1),repeat=width(C)))
def padded(F,a):
    if parse(F) is None:return None
    return F+U*a
forms=[[],[[]], [[(0,1)]], [[(0,0)]], [[(0,0)],[(0,1)]],
       [[(3,1),(0,0)]], [[(2,1)],[]], [[(2,0),(2,1)]],
       [[(1,0)],[(0,1)],[(2,1)]], [[],[]]]
padded_count=sat_cmp=val_cmp=empty_lifts=mal_rej=0
for C in forms:
    F=N.encode_formula(C); w=width(C)
    for a in range(8):
        W=padded(F,a)
        assert len(W)==len(F)+24*a
        assert parse(W)==C+[[(0,1),(0,0)]]*a
        assert sat(W)==sat(F); sat_cmp+=1;padded_count+=1
        if w:
            assert width(parse(W))==w
            for v in product((0,1),repeat=w):
                assert N.raw_verify(W,v)==N.raw_verify(F,v)
                val_cmp+=1
        elif not C and a:
            for v in ((0,),(1,)):
                assert N.raw_verify(W,v) and N.raw_verify(F,())
                empty_lifts+=1
        elif C:
            assert not sat(W)
for bad in ((1,1,1),(0,0,0),(0,1,0),(0,0,0,0,0,0),(0,0),N.encode_formula([[(0,1)]])[:-2]):
    assert parse(bad) is None
    for a in range(8):
        assert padded(bad,a) is None and not sat(bad)
        mal_rej+=1
print("actual padded packets",padded_count,"sat equivalences",sat_cmp,"same-width Val comparisons",val_cmp,
      "empty-CNF width lifts",empty_lifts,"malformed guard rejections",mal_rej)
