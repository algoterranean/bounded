"""Actual physical trace horizon contradiction: selected transition clauses.
Each clause is a local implication forced by the checked deterministic row.
Not a full Q-to-CNF compiler."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def rowbits(row,q,n,T):
    _,s,h,H,C=row
    out=Q.hot(q+2,s)+Q.hot(n+2,h)
    for head in H: out+=Q.hot(T+1,head)
    for cells in C:
        for j in range(T+1): out+=Q.be(dict(cells).get(j,0),2)
    return out
def verify_unit(clause,units,x):
    assert x in clause and all(-v in units for v in clause if v!=x)
def fixture(q,t0):
    # Fixed actual dense transition table, writes/moves and visits input.
    rows=[N.Row(min(s+1,q+1) if s+1<q else q+1,
             (1,2,0,1,2,2,2,1,0,2,1)) for s in range(q) for _ in range(972)]
    E=N.serialize(rows,q,5); F=bytearray([0,1]*3)
    M=N.Machine(F,5,q,lambda s,a,w: rows[N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    while M.s<q:
        M.step();hist.append(Q.snap(M))
    assert len(hist)==t0+1 and hist[-1][1]==q+1
    cert=Q.build(E,F,hist,2)
    assert Q.check_q(E,Q.mark(F),Q.mark([1,1]),Q.mark([]),cert)
    total=0;cases=0
    for T in range(1,t0+3):
        k=min(T,t0)
        expected=[rowbits(r,q,len(F),T) for r in hist[:k+1]]
        width=len(expected[0])
        def lits(j):
            return tuple((j*width+i+1)*(1 if b else -1) for i,b in enumerate(expected[j]))
        units=set(lits(0)); total+=width
        for j in range(1,k+1):
            antecedent=lits(j-1)
            # reference source row and physical transition at the common horizon
            a=hist[j-1]; s=a[1]; h=a[2]
            w=tuple(dict(a[4][i]).get(a[3][i],0) for i in range(5))
            assert Q.step(a,rows[N.scan_index(s,N.read_input(F,h),w)],F)==hist[j]
            for out in lits(j):
                clause=tuple(-v for v in antecedent)+(out,)
                verify_unit(clause,units,out);units.add(out);total+=1
        # If claimed horizon too short, required live reference state is
        # excluded at last row. Too long excludes terminal at intermediate row.
        # Equal horizon wrong YES conflicts actual NO.
        conflict=next(v for v in lits(k)[:q+2] if v>0)
        if T<t0:assert hist[k][1]<q
        else:assert hist[k][1]==q+1
        assert conflict in units
        units.add(-conflict);assert conflict in units and -conflict in units
        cases+=1
    return cases,total,len(cert.trace),len(E)
for q in [1,2,3,5,8]:
    print(q,fixture(q,q))
