"""Native old Q first-terminal counterexamples to UNSAT-certificate polarity."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
def packet(F,sgn,a):
    q=1; dest=q if sgn else q+1
    rows=[N.Row(dest,(0,0,0,0,0,1,1,1,1,1,1))]*972
    E=N.serialize(tuple(rows),q,5)
    M=N.Machine(F,5,q,lambda s,x,w:rows[N.scan_index(s,x,w)])
    history=[Q.snap(M)]; M.step(); history.append(Q.snap(M))
    assert M.t==1 and M.s==dest
    rec=Q.build(E,F,history,1,a)
    parsed=N.parse(E,5)
    assert Q.check_trace(E,Q.mark(F),1,rec.trace,sgn,parsed)
    assert Q.check_clock(len(F),1,1,rec.clock)
    return E,rec,parsed
sat_bad=unsat_bad=sat_good=unsat_good=0
sizes=[]
for clauses in [
    [[(0,True)]], [[(0,False)]],
    [[(0,True)],[(0,False)]], [[(0,True),(0,False)]],
    [[(0,True),(1,True)]], [[(0,True),(1,False)],[(0,False),(1,True)]]
]:
    F=N.encode_formula(clauses)
    width=1+max(v for c in clauses for v,_ in c)
    assignments=list(product((0,1),repeat=width))
    sat=any(N.raw_verify(F,a) for a in assignments)
    for a in assignments:
        val=N.raw_verify(F,a)
        for sign in (False,True):
            E,r,p=packet(F,sign,a)
            got=Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(a),r,p)
            assert got==(val if sign else not val)
            if sat:
                if got: sat_good+=1
                else: sat_bad+=1
            else:
                if got: unsat_good+=1
                else: unsat_bad+=1
            sizes.append((len(F),len(E),len(r.trace),len(r.clock)))
assert min(sat_bad,unsat_bad,sat_good,unsat_good)>0
print('actual Q valid/failing chronology with satisfiable raw F',sat_good,sat_bad)
print('actual Q valid/failing chronology with unsatisfiable raw F',unsat_good,unsat_bad)
print('packet checks',len(sizes),'max raw/code/trace/clock bits',tuple(map(max,zip(*sizes))))
