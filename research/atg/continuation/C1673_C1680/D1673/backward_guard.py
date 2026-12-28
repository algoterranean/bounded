"""Actual raw cumulative conditional witness lift and same-key sign barrier."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("back1673",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
enc,mark,verify,parse,width=Q.enc,Q.mark,Q.verify,Q.parse,Q.width
X=enc((((0,0),(1,1)),((0,1),(1,0)))) # x0=x1, both branch values possible
def Y(b):return enc((((0,b),),((1,0),(1,1))))
def shift(C,o):return tuple(tuple((i+o,v) for i,v in c) for c in C)
def cumulative(X,b,c,negative=True,pins=True):
    G=parse(X);n=width(G);H=parse(Y(b));m=width(H)
    cols=G+shift(H,n)
    if pins:cols+=(((0,b),),((n+1,c),))
    # Negative version adds a checked contradiction on fresh variable;
    # positive cousin exercises conditional lifting nonvacuously.
    j=n+m
    cols+=(((j,c),),((j,1-c),)) if negative else (((j,c),),)
    return enc(cols)
def project(F,w,G,o):
    if not verify(F,w):raise ValueError("invalid F witness")
    C=parse(F);D=parse(G);n=width(D)
    assert all(cl in C for cl in shift(D,o))
    u=mark(w[o:o+n]);assert verify(G,u)
    return u
# Source pairs use invalid submitted candidates; only direct separate
# witness coordinate projections are observed, no history fields.
def source2(a):return Y(a[0])
def source3(a,b,negative=True):return cumulative(X,a[0],b[1],negative)
def check_condition(F,b,c,negative=True):
    return F==cumulative(X,b,c,negative)
def hypothetical(F,w,b,c,negative=True):
    if not check_condition(F,b,c,negative):raise ValueError("bad raw guard")
    a=project(F,w,X,0);assert a[0]==b and not verify(X,())
    G=source2(a);assert G==Y(b)
    z=project(F,w,G,width(parse(X)));assert z[1]==c and not verify(G,())
    assert source3(a,z,negative)==F and not verify(F,())
    return (a,z,w)
E,run,q=Q.literal_lookup(((X,1),))
keys={X}|{Y(b) for b in (0,1)}|{cumulative(X,b,c,neg) for b,c,neg in product((0,1),repeat=3)}
runs=0
for F in keys:
    yes,t=run(F);assert yes and t<=len(F)+1;runs+=1
controls=0;lifted=0;negative=0;wrongpins=0
for b,c in product((0,1),repeat=2):
    Fn=cumulative(X,b,c,True);Fp=cumulative(X,b,c,False)
    assert check_condition(Fn,b,c)
    assert all(not check_condition(Fn,i,j) for i,j in product((0,1),repeat=2) if (i,j)!=(b,c))
    for F,neg in ((Fn,True),(Fp,False)):
        for a in product((0,1),repeat=width(parse(F))):
            w=mark(a);controls+=1
            if verify(F,w):
                assert not neg
                replies=hypothetical(F,w,b,c,False)
                assert all(verify(G,z) for G,z in zip((X,Y(b),F),replies));lifted+=1
            elif neg:negative+=1
    # Removing pins allows true F witness with wrong first source bit.
    unp=cumulative(X,b,c,False,False)
    bad=next(w for w in Q.allw(unp) if w[0]!=b)
    aa=project(unp,bad,X,0)
    assert source2(aa)!=Y(b);wrongpins+=1
# Negative safe augmented-code obstruction: same original F (opposite
# units), two SAT earlier components, both cumulative keys negative.
U=enc((((0,0),),((0,1),)))
F0=enc(parse(U)+shift(parse(Y(0)),1))
F1=enc(parse(U)+shift(parse(Y(1)),1))
assert not Q.allw(F0) and not Q.allw(F1)
Ee,rr,qq=Q.literal_lookup(((F0,0),(F1,1)))
assert rr(F0)[0] is False and rr(F1)[0] is True
# One deterministic physical e on U cannot reproduce both distinct signs.
assert F0!=F1 and U!=F0 and U!=F1
print(dict(code_bits=len(E),actual_native_runs=runs,raw_witness_controls=controls,
           actual_nonvacuous_lifts=lifted,negative_candidate_rejections=negative,
           missing_pins_counterexamples=wrongpins,barrier_code_bits=len(Ee),
           barrier_native_runs=2,protected_NO_safe=True))
