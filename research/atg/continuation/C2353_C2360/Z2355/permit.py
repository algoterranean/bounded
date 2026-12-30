"""Certificate-only bounded permit evaluator (finite genuine cert-discovery control)."""
from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc,compile_portfolio,run_portfolio

def membership(n,a):
    # Actual finite toy cert relation: indexed marked raw unit sign.
    return Q.val(enc([[(0,n&1)]]),Q.mark(a))

def discovered(events,t):
    # Each recorded event is an actual checked positive cert; discovery time
    # is part of bounded learner schedule, not a negative membership result.
    D=set()
    for time,s,a in events:
        if time<=t:
            assert membership(s,a)
            D.add(s)
    return D

def permit(n,a,K,events,black=False):
    return (not black and membership(n,a)
            and all(K(n)>K(s) for s in discovered(events,n) if s<n))
