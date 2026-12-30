"""Actual native historical first-terminal and capped-clock local-edge scans."""
from pathlib import Path
import sys,itertools,dataclasses
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# Actual marked unary-variable raw grammar, including variable-width changes.
projection=0
for i in range(1,7):
    F=N.encode_formula([[(0,1)]])
    G=N.encode_formula([[(0,1)],[(i,0),(i,1)]])
    for bits in itertools.product((0,1),repeat=i+1):
        if N.raw_verify(G,bits):
            assert N.raw_verify(F,bits[:1])
            projection+=1
# A deliberately wrong native machine: returns NO on short input, YES on longer.
# This yields genuine histories with incoherent semantic signs on an actual
# deletion edge, exposing precisely what model D must exclude for selected edges.
f=[[(0,1)]]; F=N.encode_formula(f); C=N.encode_formula(f+[[(0,1)]])
q=len(F)+2
rows=[]
for s in range(q):
    for a in range(4):
        for w in itertools.product(range(3),repeat=5):
            dst=q+1 if a==3 else (q if s+1==q else s+1)
            rows.append(N.Row(dst,(0,0,0,0,0,2,1,1,1,1,1)))
E=N.serialize(rows,q,5); P=N.parse(E,5); assert P
def run(F,cap,d=2):
    q,rows=P
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    while M.s<q and M.t<cap:
        M.step(); hist.append(Q.snap(M))
    if M.s<q or M.t>(len(F)+2)**d: return None
    rec=Q.build(E,F,hist,d,(1,) if M.s==q else None)
    assert Q.check_trace(E,Q.mark(F),rec.t,rec.trace,rec.yes,P)
    assert Q.check_clock(len(F),rec.t,d,rec.clock)
    return rec
p=run(F,100); c=run(C,100)
assert p and c and not p.yes and c.yes
assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark((0,)),p,P)
assert not Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark((1,)),p,P)
assert Q.check_q(E,Q.mark(C),Q.mark((1,1)),Q.mark((1,)),c,P)
assert run(F,p.t-1) is None and run(C,c.t-1) is None
dirty=bytearray(c.trace);dirty[-2]^=1
assert not Q.check_trace(E,Q.mark(C),c.t,dirty,True,P)
# Actual edge selector only reports a pair when both supplied records
# pass the historical row and clock tests and common degree/cap.
def bad(F,C,p,c,cap):
    if p is None or c is None or p.d!=2 or c.d!=2:return False
    return (not p.yes and c.yes and max(p.t,c.t)<=cap
            and Q.check_trace(E,Q.mark(F),p.t,p.trace,False,P)
            and Q.check_trace(E,Q.mark(C),c.t,c.trace,True,P)
            and Q.check_clock(len(F),p.t,p.d,p.clock)
            and Q.check_clock(len(C),c.t,c.d,c.clock))
assert bad(F,C,p,c,100)
assert not bad(F,C,p,c,max(p.t,c.t)-1)
assert not bad(F,C,p,dataclasses.replace(c,trace=dirty),100)
assert not bad(F,C,p,dataclasses.replace(c,d=3),100)
assert not bad(F,C,p,None,100)
assert not bad(C,C,c,c,100)
roster=[(C,C,c,c),(F,C,p,c),(F,C,p,None)]
assert next(i for i,(f,g,p0,c0) in enumerate(roster) if bad(f,g,p0,c0,100))==1
# Exhaustive actual finite edge-sign or timeout path lemma.
cases=0
for k in range(1,8):
    for inner in itertools.product((None,False,True),repeat=k-1):
        s=(False,)+inner+(True,)
        assert None in s or any(x is False and y is True for x,y in zip(s,s[1:]))
        cases+=1
print(f'{projection} actual raw width-truncating witness projections; native code {len(E)} bits, two genuine first terminals {p.t}/{c.t}, trace bits {len(p.trace)}/{len(c.trace)}; actual wrong NO/valid child YES, five selector negative controls + first edge index; {cases} exhaustive timeout/sign paths.')
