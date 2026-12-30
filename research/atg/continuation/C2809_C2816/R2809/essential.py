"""Physical actual same-length YES witnesses and actual NO-disjunct polarity.
The stop threshold models a machine halting at an indicated step; the
uncomputability reduction is in NOTE, not an experimental claim."""
from pathlib import Path
import sys,itertools
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
def machine(yes):
    q=1
    return N.serialize((N.Row(q if yes else q+1,(0,)*5+(1,)*6),)*972,q,5)
def record(E,F,d,a):
    q,rs=N.parse(E,5)
    M=N.Machine(F,5,q,lambda s,x,w:rs[N.scan_index(s,x,w)])
    rows=[Q.snap(M)]; M.step(); rows.append(Q.snap(M))
    assert M.s>=M.q and M.t==1
    return Q.build(E,F,rows,d,a)
T=N.encode_formula([[(0,True),(0,False)]])
S=N.encode_formula([[(0,True)]])
U=N.encode_formula([[(0,True)],[(0,False)]])
assert N.raw_verify(T,[0]) and N.raw_verify(T,[1])
assert N.raw_verify(S,[1]) and not N.raw_verify(U,[0]) and not N.raw_verify(U,[1])
def gate(stop,d,b):return bool(stop is not None and stop<=d and b)
checks=0
for d in range(1,17):
    u=Q.mark([1]*d)
    yes=machine(True); no=machine(False)
    rec0=record(yes,T,d,[0]);rec1=record(yes,T,d,[1])
    assert rec0.trace==rec1.trace and rec0.clock==rec1.clock
    assert len(rec0.assignment)==len(rec1.assignment)
    for rec in (rec0,rec1):
       assert Q.check_q(yes,Q.mark(T),u,Q.mark(()),rec)
    ns=record(no,S,d,()); nu=record(no,U,d,())
    assert not Q.check_q(no,Q.mark(S),u,Q.mark([1]),ns)
    assert Q.check_q(no,Q.mark(U),u,Q.mark([0]),nu)
    for stop in [None]+list(range(1,18)):
        out0=U if gate(stop,d,False) else S
        out1=U if gate(stop,d,True) else S
        assert (out0!=out1)==(stop is not None and stop<=d)
        switched=U if gate(stop,d,True) else S
        cand=nu if switched==U else ns
        w=[0] if switched==U else [1]
        assert Q.check_q(no,Q.mark(switched),u,Q.mark(w),cand)==(stop is not None and stop<=d)
        checks+=1
print("actual historical same-shape YES and NO source deletion tests",checks)
