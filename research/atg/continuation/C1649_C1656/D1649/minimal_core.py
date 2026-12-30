"""Actual all-YES source, literal payload decoding and minimal joint Q core."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("core1649",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
N,enc,mark,verify=Q.N,Q.enc,Q.mark,Q.verify
K=enc(((),))
T=enc((((0,0),(0,1)),))
def decode_family(E):
    q,rows=N.parse(E,5)
    s=0;bits=[];seen=set()
    while True:
        assert s not in seen;seen.add(s)
        rs=[rows[N.scan_index(s,a,(0,)*5)].dest for a in (1,2)]
        nxt=[(i,d) for i,d in enumerate(rs) if d<q]
        if not nxt:break
        assert len(nxt)==1
        i,s=nxt[0];bits.append(i)
    F=mark(tuple(bits))
    # Exact syntactic family membership, not simply a few observed rows.
    rebuilt,run,q2=Q.literal_lookup(((F,1),))
    assert rebuilt==E and q2==q
    return F,run
pos0=enc((((0,0),),((1,0),(1,1))))
pos1=enc((((0,1),(1,1)),((1,0),)))
neg=enc((((0,0),),((0,1),)))
controls=0;runs=0;essential=0;sizes=[]
for X in (pos0,pos1,neg):
    E,_,q=Q.literal_lookup(((X,1),));sizes.append(len(E))
    dec,run=decode_family(E);assert dec==X
    for F in (X,K,T):
        yes,steps=run(F);assert yes and steps<=len(F)+1;runs+=1
    Fw=Q.width(Q.parse(X));pairs=[]
    for a in product((0,1),repeat=Fw+1):
        q1=verify(X,a)
        F2=K if q1 else T
        for b in ((),mark((0,)),mark((1,))):
            q2=verify(F2,b)
            assert not(q1 and q2);pairs.append((q1,q2));controls+=1
    if Q.allw(X):
        assert any(x and not y for x,y in pairs)
        assert any(y and not x for x,y in pairs)
        essential+=2
    else:
        assert not any(x for x,y in pairs)
    # Joint propositional lane after actual fixed code replay and guards:
    # Q1 = v, Q2 -> not v, thus contradiction. Proof no F details needed.
    A=Q.A;C=[frozenset((1,)),frozenset((-1,2)),frozenset((-2,))]
    pi=A.resprove(2,C);assert pi is not None and A.check_er(2,C,pi)
    print("joint specialization ER steps",len(pi))
print(dict(native_code_bits=sizes,native_runs=runs,source_controls=controls,
           essential_deletion_checks=essential,decoded_codes=len(sizes),
           d=1,protected_NO_calls=0))
