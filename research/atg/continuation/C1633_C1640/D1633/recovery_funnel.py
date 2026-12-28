"""Actual raw protected-or-recovery source fixture, essential local Q core.
Uses D1617 exact literal trie and D1609/A1518 original raw ER checker."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("recovery_fixture",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
R=Q.R;A=Q.A;enc=Q.enc;parse=Q.parse;mark=Q.mark;verify=Q.verify
K0=enc((((0,0),),));K1=enc((((0,1),),))
F0=enc((((0,0),(0,1)),))
F1=enc((((0,1),),((0,0),(0,1))))
E,run,q=Q.literal_lookup(((K0,0),(K1,0)))
assert run(K0)[0] is False and run(K1)[0] is False
B=R.target(K1,0)
# Candidate roster obtained by enumerating one hypothetical current
# witness bit in actual source branch selecting the K0 witness.
roster=tuple(mark((0,)) for x in (0,1) if x==0)
assert len(roster)==1
controls=0;cores=0
for F in (F0,F1):
    assert run(F)[0] is True
    # genuine source first Q: valid marker + current raw witness.
    # actual source suffix uses original Val on first separate word.
    # if invalid, submit invalid challenge on physical NO key (passes);
    # if valid, branch K_x with candidate x (fails).
    for x,m in product((0,1),repeat=2):
        w=(x,m);q1=verify(F,w)
        K=K1 if x else K0
        challenge=mark((x,)) if q1 else ()
        assert run(K)[0] is False
        q2=not verify(K,challenge)
        assert not(q1 and q2);controls+=1
        if q1 and x==0:
            assert verify(F,roster[0])
        if q1 and x==1:
            assert verify(B,mark((0,x)))
    # Joint Boolean lane with genuine native fixed-sign records:
    # pass1 = marker AND Val(core,x), pass2 = NOT pass1.
    G=A.Builder(2)
    v=G.const(1) if F==F0 else 1
    z=G.land(2,v)
    C=G.C+[frozenset((z,)),frozenset((-z,))]
    pi=A.resprove(G.n,C);assert pi is not None and A.check_er(G.n,C,pi)
    for drop in (0,1):
        Cdrop=G.C+[frozenset(((z if drop else -z),))]
        assert A.resprove(G.n,Cdrop) is None;cores+=1
    r=next((w for w in roster if verify(F,w)),None)
    if r is not None:
        print("roster-positive branch",r,"joint ER steps",len(pi))
    else:
        # all actual valid w have x=1, so protected route by branch1.
        # circuit outputs select=1, target OR selector=0, copied x.
        T={"g":[["1"],["0"]],"o":[2,3,1]}
        n,C=A.counterexample(F,(B,),(False,),T);proof=A.resprove(n,C)
        assert proof is not None and A.check_er(n,C,proof)
        print("roster-empty relative branch","relative ER steps",len(proof),"joint ER steps",len(pi))
print(dict(actual_code_bits=len(E),physical_runs=12,actual_source_controls=controls,
           essential_core_deletion_checks=cores,roster_size=len(roster)))
