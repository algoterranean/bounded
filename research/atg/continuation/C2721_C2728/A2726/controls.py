"""Actual historical raw threshold padding and chosen native EF checker.
Ordinary proof checker p-equivalent to standard EF, not Oliveira numbering."""
from pathlib import Path
import importlib.util,sys,itertools
C=Path(__file__).resolve().parents[2]
sp=importlib.util.spec_from_file_location("a2694",C/"C2689_C2696/A2694/controls.py")
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
P=A.prev;Q=A.Q;raw=P.raw
sp2=importlib.util.spec_from_file_location("ef2538",C/"C2537_C2544/D2538/ef_signed.py")
E=importlib.util.module_from_spec(sp2);sys.modules[sp2.name]=E;sp2.loader.exec_module(E)
def pad(F,p):return F+[[1,-1]]*(len(p)+1)
def rawpad(F,p):return raw(pad(P.ordered_parse(F),p))
def lift(w):return w if w else [0]
def check(p,F,proof):
    try:
        if raw(P.ordered_parse(F))!=F:return False
        return E.check_ef(rawpad(F,p),proof)
    except (ValueError,TypeError,IndexError,AssertionError):return False
def sat(F,w):return Q.val(raw(F),Q.mark(w))
forms=[[],[[]],[[1]],[[1],[-1]],[[1,-1]],[[2],[-2]],[[1,2],[-1],[-2]],[[1,-2],[2,-1]],[[3]]]
comp=0;projections=0;lenchecks=0;max_ratio=0
for F in forms:
    G=raw(F);n=P.width(F)
    for L in [0,1,2,5,17]:
        p=[0]*L;H=rawpad(G,p)
        assert len(H)==len(G)+24*(L+1) and len(H)>=L
        lenchecks+=1
        for w in itertools.product((0,1),repeat=n):
            w=list(w);u=lift(w)
            assert bool(sat(F,w))==bool(Q.val(H,Q.mark(u)));comp+=1
        for w in itertools.product((0,1),repeat=max(1,n)):
            if Q.val(H,Q.mark(w)):
                assert sat(F,w[:n]);projections+=1
proofs=0;proofbits=0;padbits=0;rejects=0;ordinarytreechecks=0
for F in [[[]],[[1],[-1]],[[2],[-2]],[[1,2],[-1],[-2]]]:
    G=raw(F)
    for L in [0,2,5]:
        p=[1]*L;H=rawpad(G,p)
        er=P.RUP(H).finish();assert A.check_er_native(H,er)
        ef=E.convert(H,er)
        # check_ef returns metadata/None/bool depending actual version.
        assert E.check_ef(H,ef)
        assert check(p,G,ef)
        assert not check([1]*(L+1),G,ef)
        assert not check(p,G,ef[:-1])
        assert not check(p,raw([[1,-1]]),ef)
        # Actual ordinary expanded formula from proof checker has duplicate
        # taut clauses preserved in conjunction; target proof differs.
        assert not E.check_ef(G,ef)
        proofs+=1;proofbits+=len(ef);padbits+=len(H);rejects+=4
print('literal threshold length checks',lenchecks,'marked Val lift/equivalence',comp,'projected actual witnesses',projections)
print('genuine native EF threshold-wrapper records',proofs,'padded raw bits',padbits,'EF proof bits',proofbits,
      'wrong threshold, truncation, wrong formula and unpadded-proof rejects',rejects)
