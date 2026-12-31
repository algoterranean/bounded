"""Actual signed CP-or-ER relation for fixed exterior powered rank image.
Malformed guard: distinguished empty NO-domain response, no fake EF proof.
"""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3249_C3256/ROOT3255'))
sys.path.insert(0,str(R/'C2537_C2544/R2537'))
import power3255 as P
from native_prefix import check_er_native,encode_proof
W=P.W

def signed_pos(cp):
    return W.mark((1,)+tuple(cp))
def signed_neg(pi):
    return W.mark((0,)+tuple(pi))

def unpack(z):
    v=W.unmark(z)
    if v is None or len(v)<1:return None
    return v[0],tuple(v[1:])

def check_core(r,z):
    """Actual ordinary rank reduction, same CP and marked checker.
    Called on paid literal rank CNF for gated power input, or small fixtures."""
    x=unpack(z)
    if x is None:return False
    tag,p=x
    if tag==1:return r.cp(p)
    return check_er_native(tuple(r.raw)+(1,),p)

def check(X,z,j,a):
    # unguarded words are NOT claimed rank-positive/negative:
    # totality has special tag0 empty payload on malformed inputs.
    if not P.guard(X,j,a):return z==signed_neg(())
    q=unpack(z)
    if q is None:return False
    tag,p=q
    if tag==1:return P.verify(X,W.mark(p),j,a)
    r=P.rank_reduce(X,j,a)
    return check_core(r,z)
