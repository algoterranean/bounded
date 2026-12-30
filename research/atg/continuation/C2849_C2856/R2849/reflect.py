"""Actual literal native payload-only state family; no simulation of abstract or fake replies."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
def payload_code(F):
    q=len(F)+1
    rows=[N.Row(q,(1,0,0,0,0,1,1,1,1,1,1))]*972
    for b in F: rows.extend([N.Row(q,(2 if b else 1,0,0,0,0,1,1,1,1,1,1))]*972)
    return N.serialize(tuple(rows),q,5)
def read_payload(E):
    q,t=N.parse(E,5)
    return bytearray(t[j*972].actions[0]==2 for j in range(1,q))
def physical(E,F,a,d=1):
    q,rows=N.parse(E,5)
    M=N.Machine(F,5,q,lambda s,x,w:rows[N.scan_index(s,x,w)])
    hist=[Q.snap(M)]; M.step();hist.append(Q.snap(M))
    assert M.s==q and M.t==1
    return Q.build(E,F,hist,d,a), (q,rows)
fixtures=[
    [[(0,True)]], [[(0,False)]], [[(0,True)],[(0,False)]],
    [[(0,True),(1,True)]], [[(0,True),(1,False)],[(0,False),(1,True)]],
    [[(0,True),(0,False)]],
]
checks=formbits=codebits=tracebits=0
for clauses in fixtures:
    F=N.encode_formula(clauses)
    E=payload_code(F)
    assert read_payload(E)==bytearray(F)
    n=1+max(v for c in clauses for v,_ in c)
    expected=sum(N.raw_verify(F,a) for a in product((0,1),repeat=n))
    count=0
    rec0,parsed=physical(E,F,[])
    for a in product((0,1),repeat=n):
        rec=Q.Certificate(rec0.q,rec0.b,rec0.n,rec0.t,rec0.d,True,rec0.trace,rec0.clock,Q.mark(a))
        h=Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(()),rec,parsed)
        assert h==N.raw_verify(F,a)
        count+=h;checks+=1
        # Misclaiming NO cannot avoid the witness obligation.
        bad=Q.Certificate(rec.q,rec.b,rec.n,rec.t,rec.d,False,rec.trace,rec.clock,rec.assignment)
        assert not Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(()),bad,parsed)
        checks+=1
    assert count==expected
    formbits+=len(F);codebits+=len(E);tracebits+=len(rec0.trace)
    print('raw',len(F),'actual code',len(E),'actual one-step trace',len(rec0.trace),'valid replies',count)
print('actual positive/negative packet validation',checks,'raw bits',formbits,
      'native code bits',codebits,'one-step physical trace bits',tracebits)
