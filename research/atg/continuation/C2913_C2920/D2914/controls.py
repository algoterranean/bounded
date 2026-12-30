"""Finite native Q controls for score-max packed counterexamples."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
cap=3
# Three literal native five-tape codes, actual dense serialized transition tables.
def code(sign):
    dest=0 if sign is None else (1 if sign else 2)
    E=N.serialize([N.Row(dest,(0,0,0,0,0,1,1,1,1,1,1))]*N.SCAN_D,1,5)
    p=N.parse(E,5);assert p
    return E,p
codes={s:code(s) for s in (True,False,None)}
def run(E,p,F):
    q,rows=p
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    while M.s<q and M.t<cap:M.step();hist.append(Q.snap(M))
    return (None if M.s<q else M.s==q),hist

def raw(rows):return N.encode_formula(rows)
def restrict(rows,bits):return rows+[[(i,b)] for i,b in enumerate(bits)]
def witnesses(rows,n):return [w for w in product((0,1),repeat=n) if N.raw_verify(raw(rows),w)]
# Formula forces x=1, y=0, both constant strategies fail different prefixes.
F=[[(0,1)],[(1,0)]];n=2;w=(1,0);assert N.raw_verify(raw(F),w)
records=0
for q in (3,6,12):
    roster=[codes[(True,False,None)[i%3]] for i in range(q)]
    paths=[];options=[]
    for E,p in roster:
        bits=()
        for j in range(n):
            sign,_=run(E,p,raw(restrict(F,bits+(0,))))
            bits+=(0 if sign is True else 1,)
        assert not N.raw_verify(raw(F),bits)
        paths.append(bits)
        options.append([(j,a) for j in range(n+1) for a in witnesses(restrict(F,bits[:j]),n)])
    # Maximize the single sum over witness-bearing prefixes. Finite control
    # enumerates all possibilities; formal bounded theory uses Σ1 induction.
    if q<=6:
        chosen=max(product(*options),key=lambda a:sum(j for j,w in a))
    else:chosen=tuple(max(xs) for xs in options)
    score=sum(j for j,a in chosen)
    for i,((E,p),bits,(j,a)) in enumerate(zip(roster,paths,chosen)):
        assert j<n and all(k<=j for k,b in options[i])
        assert N.raw_verify(raw(restrict(F,bits[:j])),a)
        child0=raw(restrict(F,bits[:j]+(0,)))
        sign,hist=run(E,p,child0)
        if bits[j]==0:
            assert sign is True and not witnesses(restrict(F,bits[:j]+(0,)),n)
            # Every possible returned assignment (including malformed lengths)
            # rejected by actual Q, even with genuine terminal history and clock.
            for d in (1,2,3):
                for k in range(n+2):
                    for b in product((0,1),repeat=k):
                        rec=Q.build(E,child0,hist,d,b)
                        assert Q.check_trace(E,Q.mark(child0),rec.t,rec.trace,True,p)
                        assert not Q.check_q(E,Q.mark(child0),Q.mark((1,)*d),Q.mark(()),rec,p)
                        records+=1
        else:
            assert sign is not True and N.raw_verify(child0,a)
            if sign is False:
                for d in (1,2,3):
                    rec=Q.build(E,child0,hist,d)
                    assert Q.check_trace(E,Q.mark(child0),rec.t,rec.trace,False,p)
                    assert not Q.check_q(E,Q.mark(child0),Q.mark((1,)*d),Q.mark(a),rec,p)
                    records+=1
            else:
                assert all(row[1]<p[0] for row in hist)
                records+=1 # capped timeout: no first-terminal among actual rows
    print('native roster',q,'max score',score,'prefix paths',paths[:3],'all scoped row challenges fail')
print('actual checked terminal/clock/Val rejection or timeout',records)
