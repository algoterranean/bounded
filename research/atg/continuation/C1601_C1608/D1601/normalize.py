"""Actual raw forced-bit view and same-record guarded suffix rewrite."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1521_C1528"/"D1524"/"sandwich.py"
spec=importlib.util.spec_from_file_location("normalize_native",P.parents[2]/"C1201"/"native_wrapper1130.py")
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
src=P.read_text();exec(src[src.index("def mark("):src.index("TAG0=")])
def unit_view(F):
    cs=parse(F)
    if cs is None:return None
    forced={};steps=[]
    while True:
        changed=False
        for c in cs:
            if any(j in forced and forced[j]==b for j,b in c):continue
            rest=set((j,b) for j,b in c if j not in forced)
            if not rest:return None
            if len(rest)==1:
                j,b=next(iter(rest));forced[j]=b;steps.append((j,b));changed=True
        if not changed:return forced,mark(tuple(forced.get(j,0) for j in range(width(cs)))),steps
def allw(F):
    return [mark(a) for a in product((0,1),repeat=width(parse(F))) if verify(F,mark(a))]
# Randomly generated actual raw small CNFs: forced outputs agree with
# all actual marked satisfying assignments, not assumed to make proxy valid.
import random
rng=random.Random(1601);checks=0
for _ in range(100):
    cs=tuple(tuple((rng.randrange(4),rng.randrange(2)) for i in range(rng.randrange(0,5))) for j in range(rng.randrange(1,6)))
    F=enc(cs);ws=allw(F);view=unit_view(F)
    if ws:
        assert view is not None
        d,pr,steps=view
        for w in ws:
            assert len(w)==len(pr)
            assert all(unmark(w)[j]==b for j,b in d.items());checks+=1
    if view is None:assert not ws
# Small actual native prefix-tag fixture with one forced chain and opaque residual.
Q=Path(__file__).resolve().parents[2]/"C1553_C1560"/"D1553"/"factory.py"
sp=importlib.util.spec_from_file_location("normal_code_fixture",Q)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
core=enc((((0,1),),((0,0),(1,1)),((2,1),(3,1))))
E,run,(X,b)=A.make((core,enc(())),(1,1))
F=A.F(0,X[0]);yes,t=run(F);assert yes
forced,proxy,steps=unit_view(F);assert forced[1]==forced[2]==1 and not verify(F,proxy)
ws=allw(F);assert ws
# Original source observes actual Val, exact width, forced bit and real
# physical clock; normalized source uses constants and computed forced bit
# only under original passing-Q guard. The proxy itself never enters Q.
def orig(w):
    assert verify(F,w)
    data=(int(verify(F,w)),len(w)%2,unmark(w)[2],t%2,E[-2])
    return A.F(1,X[1],data)
def norm():
    data=(1,len(proxy)%2,forced[2],t%2,E[-2])
    return A.F(1,X[1],data)
new=norm();assert all(orig(w)==new for w in ws)
assert run(new)[0];assert verify(new,mark((0,)))
print(dict(random_actual_witness_forced_checks=checks,actual_native_code_bits=len(E),real_yes_witnesses=len(ws),
           forced_count=len(forced),proxy_genuinely_invalid=not verify(F,proxy),same_suffix_keys=len(ws),
           actual_native_runs=2))
# Complete semantic invariance is coNP-hard: all first reservoir witnesses
# genuine, branch dummy AND valid(X,projected a).
def reservoir(X):
    n=width(parse(X));return enc(tuple(((i,0),(i,1)) for i in range(n+1)))
tests=0;invariants=0
for table in product((0,1),repeat=4):
    xs=list(product((0,1),repeat=2))
    X=enc(tuple(tuple((j,1-z) for j,z in enumerate(a)) for a,b in zip(xs,table) if not b)
          +(((0,0),(0,1)),((1,0),(1,1))))
    T=reservoir(X)
    values=set()
    for w in allw(T):
        a=unmark(w);values.add(bool(a[-1] and verify(X,mark(a[:-1]))));tests+=1
    assert (len(values)==1)==(not any(table))
    invariants+=len(values)==1
print(dict(raw_invariance_controls=tests,invariant_unsat_tables=invariants))
