"""Original historical Q: fixed exterior cap, first terminal, supplied Val."""
from pathlib import Path
import sys
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def chain(q,yes):
    rows=[]
    for s in range(q):
        dest=s+1 if s+1<q else q+(not yes)
        rows.extend([N.Row(dest,(0,)*5+(1,)+(1,)*5)]*(4*3**5))
    return N.serialize(rows,q,5)

def bounded(E,F,d,v):
    parsed=N.parse(E,5);q,rows=parsed
    M=N.Machine(F,5,q,lambda st,a,w:rows[N.scan_index(st,a,w)])
    hist=[Q.snap(M)]
    for i in range((len(F)+2)**d):
        M.step();hist.append(Q.snap(M))
        if M.s>=q:return Q.build(E,F,hist,d,v),parsed
    return None,parsed

checks=timely=timeout=no=0
for clauses,vals in (([],()),([[(0,1)]],(1,)),([[(0,0)]],(0,))):
    F=N.encode_formula(clauses)
    assert N.raw_verify(F,vals)
    for q,yes,d in product(range(1,5),(False,True),(1,2)):
        E=chain(q,yes)
        rec,parsed=bounded(E,F,d,vals)
        positive=q<=(len(F)+2)**d and yes
        accepted=rec is not None and Q.check_q(E,Q.mark(F),Q.mark((1,)*d),
                                               Q.mark(vals),rec,parsed)
        assert accepted==positive
        hard=not accepted
        assert hard==(q>(len(F)+2)**d or not yes)
        checks+=1
        if rec is None:
            timeout+=1
        elif yes:
            timely+=1
            assert rec.t==q and rec.yes
            # Caller-supplied same witness fixes assignment, not a SAT call.
            if vals:
                from dataclasses import replace
                bad=replace(rec,assignment=Q.mark((1-vals[0],)))
                assert not Q.check_q(E,Q.mark(F),Q.mark((1,)*d),Q.mark(vals),bad,parsed)
                assert Q.check_q(E,Q.mark(F),Q.mark((1,)*d),Q.mark(vals),rec,parsed)
        else:
            no+=1
            assert rec.t==q and not rec.yes
            # A genuine SAT witness always blocks the local NO branch.
            assert not Q.check_q(E,Q.mark(F),Q.mark((1,)*d),Q.mark(vals),rec,parsed)
print('actual fixed-cap Q controls',checks,'timely YES',timely,'timeout',timeout,'NO challenged by Val',no)
