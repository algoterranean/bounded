"""Finite schematic first-terminal/dummy cover controls, not an actual native compiler or EF proof translation."""
from itertools import product
ws=list(product((0,1),repeat=2))
lits=(-2,-1,1,2)
cs=[()]+[(x,) for x in lits]+[(x,y) for x in lits for y in lits if x<y]
fs=[()]+[(c,) for c in cs]+[(c,d) for c in cs for d in cs]
def val(f,w):
    return w is not None and all(any(w[abs(x)-1]==(x>0) for x in c) for c in f)
def term(e):return bool(e)  # 0 means genuine NO, 1 means genuine YES
def Q(e,f,w,z):
    return val(f,z) if term(e) else not val(f,w)
total=unsat=certified_checks=0
for f in fs:
    for w in ws+[None]:
        e=int(val(f,w))
        z=w if e else None
        assert Q(e,f,w,z)
        total+=1
    if any(val(f,w) for w in ws):continue
    unsat+=1
    assert Q(0,f,None,None)
    assert not any(Q(1,f,None,z) for z in ws+[None])
    for e,z,w in product((0,1),ws+[None],ws+[None]):
        certified=any(Q(e,f,None,d) for d in ws+[None])
        if certified and Q(e,f,w,z):
            assert not val(f,w)
        certified_checks+=1
print(dict(raw_formulas=len(fs),two_code_weaker_checks=total,unsat_dummy_cover_cases=unsat,dummy_certified_implications=certified_checks))
