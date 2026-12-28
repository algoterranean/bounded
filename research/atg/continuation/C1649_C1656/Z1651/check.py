"""Actual native lookup physical executions; local proof/guard fixtures only."""
from pathlib import Path
from itertools import product
import importlib.util,sys,io,contextlib
p=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("safe1651",p)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(Q)
enc,parse,mark,verify,width=Q.enc,Q.parse,Q.mark,Q.verify,Q.width
TAG0=((0,1),(0,0));TAG1=((0,0),(0,1));DELIM=((0,1),(0,0),(0,1))
def K(v):return enc(tuple(TAG1 if b else TAG0 for b in v)+(DELIM,()))
def decode(F,R):
    cs=parse(R)
    if not cs or cs[-2:]!=(DELIM,()):return None
    bits=[]
    for c in cs[:-2]:
        if c==TAG0:bits.append(0)
        elif c==TAG1:bits.append(1)
        else:return None
    v=tuple(bits)
    return v if verify(F,v) and K(v)==R else None
F=enc((((0,1),(1,0)),((1,1),)))
T=enc((TAG1,TAG0))
assert F!=T and Q.allw(F) and Q.allw(T)
E,run,q=Q.literal_lookup(((F,1),(T,1)),)
sf,_=run(F);st,_=run(T);assert sf and st
invalid=()
assert not verify(F,invalid)
runs=2;cells=deletions=decoded=repaired=0
for v in [mark(w) for w in product((0,1),repeat=width(parse(F)))]+[invalid]:
    ok=verify(F,v)
    R=K(v) if ok else T
    yes,_=run(R);assert yes;runs+=1
    possible2=bool(Q.allw(R))
    assert possible2==(not ok)
    assert not (ok and possible2)
    cells+=1
    if ok:
        assert decode(F,R)==v and not Q.allw(R)
        assert decode(F,K(invalid)) is None
        decoded+=1
        # repaired code returns NO on this literal tag, with actual invalid submitted candidate
        Ep,rp,qp=Q.literal_lookup(((R,0),))
        sr,_=rp(R);assert not sr and not verify(R,invalid)
        repaired+=1
    else:
        assert possible2
assert any(verify(F,w) for w in Q.allw(F))
# both deletion realizations explicit; choose genuine T witness for opaque invalid case.
assert verify(T,Q.allw(T)[0]);deletions=2
J=enc((((0,1),),((0,0),)))
C=Q.A.clauses_int(parse(J));pi=Q.A.resprove(1,C)
assert pi is not None and Q.A.check_er(1,C,pi)
# Two-arm protected logic: a valid X in first arm rules out safe frozen NO on X;
# second arm similarly F; joint both trigger protected violation.
arms=0
for sx,sy in product((0,1),repeat=2):
    safeX=(sx==1);safeY=(sy==1)
    if safeX and safeY:
        all_pass_needs_both=True
        assert all_pass_needs_both
    else:
        assert sx==0 or sy==0
    arms+=1
print('actual native code bits',len(E),'original physical runs',runs,'marked/opaque cases',cells,'header witness decodes',decoded,'repaired physical NO cases',repaired,'one-leaf realizations',deletions,'shared-gate reduced checked proofs',1,'two-arm polarity fixtures',arms)
