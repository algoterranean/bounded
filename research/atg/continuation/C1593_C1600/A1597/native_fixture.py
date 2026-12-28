"""Concrete native delayed witness fixture; general self-fold compiler inherited."""
from pathlib import Path
import importlib.util,sys
from itertools import product
P=Path(__file__).resolve().parents[2]/"C1553_C1560"/"D1553"/"factory.py"
sp=importlib.util.spec_from_file_location("a1597_native",P)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
enc,mark,unmark,verify=A.enc,A.mark,A.unmark,A.verify
# Old residual SAT; its two-bit witness may be read adaptively.
R=enc((((0,1),(1,1)),))
S=[a for a in product((0,1),repeat=2)if verify(R,mark(a))]
# Degree-two feature menu for this small fixture equals all S.
M=S
# Target imposes first variable true and allows remaining witness bits.
T=enc((((0,1),),((1,0),(1,1)),((2,0),(2,1))))
def body(a,eta):
    j=eta%2;x=a[j];y=a[(j+x+1)%2]
    return (1,x,y)
def lift(a,eta):return mark((0,)+body(a,eta))
runs=matches=stops=0
for include_menu in (False,True):
    # Exact physical code payload includes the witness menu data, if supplied.
    payload=tuple(x for a in M for x in a) if include_menu else ()
    E,physical,(X,b)=A.make((T,payload),(int(include_menu),0))
    assert X[1]==payload
    K=A.F(0,X[0])
    first=()
    assert not verify(K,first)
    # Enumerate late descriptor without knowing actual physical record yet.
    candidates=[lift(a,eta)for a in M if include_menu for eta in range(8)if verify(K,lift(a,eta))]
    sig,t=physical(K);runs+=1;assert sig==bool(candidates)
    # Later actual source reuses exact raw K, with descriptor derived from
    # literal visible code and genuine earlier elapsed terminal time.
    eta=(t+E[-2])%8
    wlate=lift(S[-1],eta);assert verify(K,wlate)
    if sig:
        assert any(w==wlate for w in candidates)
        assert verify(K,candidates[0]);matches+=1
    else:stops+=1
print(dict(fresh_native_runs=runs,anticipated_descriptor_repeats=matches,deliberate_uncovered_upgrades=stops))
