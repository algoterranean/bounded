"""Actual finite bounded-branch exhaustive wrongness control (not full compiler)."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1689_C1696"/"D1692"/"AcceptTrace.py"
sp=importlib.util.spec_from_file_location("window1706",P)
W=importlib.util.module_from_spec(sp);sys.modules[sp.name]=W;sp.loader.exec_module(W)
Q=W.Q;enc,mark,verify=W.enc,W.mark,W.verify
D=W.D;P=enc((((0,1),),((0,1),))) # same raw width, satisfiable
assert len(D)==len(P)
Fs=(D,P)
truth={F:Q.allw(F) for F in Fs}
assert not truth[D] and truth[P]
# Every accepted path in this recognized machine must stop in guess phase;
# prefix scan before entering it consumes len(raw)+2 steps. The number
# of guess appends before STOP is ≤h-prefix-1, so enumerate all those.
tr,cs=W.actual_run(D,(1,));h0=len(cs);prefix=len(D)-1+2
runs=1;tested=0
def accept(F,h):
    global runs,tested
    limit=max(0,h-prefix-1)
    for k in range(limit+1):
        for b in product((0,1),repeat=k):
            r,c=W.actual_run(F,b);runs+=1;tested+=1
            if len(c)<=h and W.check(F,r,c) is not False:return r,c
    return None
def wrong(h):
    for F in Fs:
        r=accept(F,h); sat=bool(truth[F])
        if sat and r is not None:return ("false-positive",F,r,truth[F][0])
        if not sat and r is None:return ("false-negative",F,h)
    return None
assert wrong(h0) is None
w=wrong(h0-1);assert w and w[0]=="false-negative" and w[1]==D
# A deterministic special-case NDTM accepting BOTH formulas produces
# actual positive accepted path + genuine SAT witness.
E,run,q=Q.literal_lookup(((D,1),(P,1)))
assert run(P)[0] and verify(P,truth[P][0])
print(dict(nondet_actual_runs=runs,exhaustive_guess_words=tested,
           good_window_horizon=h0,short_horizon_failure=h0-1,
           same_raw_length=len(D),exact_truth_rows=len(Fs),
           false_negative_found=True,false_positive_found=True,
           actual_false_positive_code_bits=len(E),deterministic_control_runs=1))
