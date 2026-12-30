"""Actual native code metadata and historical literal KPT source pollution.
Metadata states are unreachable; their bits are nevertheless visible to a
fully code-inspecting ordinary FP challenger.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2297_C2304/L2302'))
import portfolio as base
Q,N,P=base.Q,base.N,base.P

def make(w):
    w=tuple(w); assert w and all(b in (0,1) for b in w)
    q=len(w)+1
    stay=(0,)*5+(1,)*6
    rows=[N.Row(q+1,stay)]*972
    for b in w:
        # All valid scan rows of this inaccessible state encode its bit in
        # the first work-cell write action. State0 always halts at NO.
        rows += [N.Row(q+1,(b,)+stay[1:])]*972
    rows=tuple(rows); E=N.serialize(rows,q,5)
    assert N.parse(E,5)==(q,rows)
    return E,(q,rows),Q.mark((1,))

def challenge(E):
    """Uniform FP, from actual serialized code only, no private metadata."""
    ep=N.parse(E,5)
    if ep is None or ep[0]<2:
        return base.enc((((0,1),),)),(1,)
    q,rows=ep
    vals=tuple(rows[s*972].actions[0] for s in range(1,q))
    if any(b not in (0,1) for b in vals):
        return base.enc((((0,1),),)),(1,)
    return base.enc(tuple(((i,b),) for i,b in enumerate(vals))),vals

def replay(E,ep,u,F):
    raw=Q.unmark(F); assert raw is not None
    q,rows=ep
    M=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[P.snap(M)]; M.step(); hist.append(P.snap(M))
    assert M.s==q+1
    z=Q.packet(P.build(E,raw,hist,len(Q.unmark(u)),None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z

def pad(E,ep,x):
    """Genuine legal dead-state extension of ANY actual parsed code.
    New terminal numbers are substituted into old destination fields;
    actual reachable paths keep prior live states and actions.
    """
    q,rs=ep; assert N.parse(E,5)==ep; x=tuple(x)
    r=q+len(x)
    def remap(d):return r if d==q else r+1 if d==q+1 else d
    rr=[N.Row(remap(row.dest),row.actions) for row in rs]
    for b in x:
        assert b in (0,1)
        rr += [N.Row(r+1,(b,)+(0,)*4+(1,)*6)]*972
    rr=tuple(rr); out=N.serialize(rr,r,5); assert N.parse(out,5)==(r,rr)
    return out,(r,rr)
