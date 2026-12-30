"""Tiny schematic finite band/parameter validation, not native proof generation."""
from itertools import product
bits=list(product((0,1),repeat=2))
clauses=[(),(1,),(-1,),(2,),(-2,),(1,-2),(-1,2),(1,-1)]
fs=[()] + [(c,) for c in clauses]+[(c,d) for c in clauses for d in clauses]
def val(f,w):return all(any(w[abs(i)-1]==(i>0) for i in c) for c in f)
truth=[any(val(f,w) for w in bits) for f in fs]
neg=[i for i,t in enumerate(truth) if not t]
# Parameter bit vectors denote accepted certificate set in this tiny band.
good=set(neg)
params=[good,set(),set(range(len(fs))),set(neg[1:]),set(neg)|{0}]
valid=[]
for p in params:
    safe=all(not val(fs[i],w) for i in p for w in bits)
    cover=all(truth[i] or i in p for i in range(len(fs)))
    if safe and cover:valid.append(p)
assert valid==[good]
# Each index below denotes Cook raw for failure of an innermost universal.
# R(y,z,v) := not Val(F(y,z),v). Pi3 truth and validator matrix.
trials=0
for ids in product(range(0,len(fs),5),repeat=4):
    source=lambda y,z:ids[2*y+z]
    actual=all(any(all(not val(fs[source(y,z)],v) for v in bits) for z in (0,1)) for y in (0,1))
    for p in params:
        accepts=p in valid and all(any(source(y,z) in p for z in (0,1)) for y in (0,1))
        assert not accepts or actual
    assert all(any(source(y,z) in good for z in (0,1)) for y in (0,1))==actual
    trials+=1
print(dict(raw_formulas=len(fs),safe_complete_parameters=len(valid),pi3_finite_trials=trials,parameter_checks=trials*len(params)))
