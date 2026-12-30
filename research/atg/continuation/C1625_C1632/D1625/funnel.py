"""Exact raw joint-failure and relative funnel fixture, using literal
native table and original marked verifier. Small ER proof search ONLY
for checking finite examples (not the general EF proof transformation)."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("joint_funnel_fixture",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
R=Q.R;A=Q.A;enc=Q.enc;parse=Q.parse;mark=Q.mark;verify=Q.verify
F=enc((((0,0),(0,1)),)) # first query taut, default physical YES
K=enc((((0,1),),))       # second/third same raw, literal table NO
E,run,q=Q.literal_lookup(((K,0),))
sf,tf=run(F);sk,tk=run(K);assert sf and not sk
# actual W fixture: separate YES witness x of F; first later challenge
# K receives !x, next repeat receives x. Same genuine NO record.
rows=[]
for x in (0,1):
    w=mark((x,));assert verify(F,w)
    v1=verify(K,mark((1-x,)));v2=verify(K,mark((x,)))
    assert v1 or v2
    rows.append((x,not v1,not v2))
# J all-pass circuit of this fixed physical fixture reduces to actual
# raw taut F AND x AND !x. Exact original record checks are fixed true
# by physical fixture; we do NOT compile general packed Q to gates here.
J=enc(tuple(parse(F))+(((0,1),),((0,0),)))
C=A.clauses_int(parse(J));jproof=A.resprove(1,C)
assert jproof is not None and A.check_er(1,C,jproof)
# Protected target in this relative fixture is genuinely SAT; thus
# accepted relative route is not an absolute negative assertion.
B=R.target(K,0)
assert Q.allw(B)
# local route when first NO fails: !x -> B branch0 carrying !x
# choose gate2=true, gate3=false; select tag=1,target selector=0,data=!x
T1={"g":[["1"],["0"]],"o":[2,3,-1]}
T2={"g":[["1"],["0"]],"o":[2,3,1]}
# Restrict local path to actual first failure with fixed clauses.
for label,guard,T in [("first",((0,0),),T1),("second",((0,1),),T2)]:
    Fguard=enc(tuple(parse(F))+(guard,));n,C=A.counterexample(Fguard,(B,),(False,),T)
    pi=A.resprove(n,C);assert pi is not None and A.check_er(n,C,pi)
    print(label,"local relative ER steps",len(pi))
# Mux T(w) = if !x then !x else x. Both selected witness bits necessarily1.
# gate2=x AND !x (false), gate3=1 tag, gate4=0 selector.
T={"g":[["a",1,-1],["1"],["0"]],"o":[3,4,-2]}
for x in (0,1):
    z=A.evalc(T,(x,));assert z[0] and verify(B,mark(z[1:]))
n,C=A.counterexample(F,(B,),(False,),T);pi=A.resprove(n,C)
assert pi is not None and A.check_er(n,C,pi)
bad={"g":T["g"],"o":[3,4,2]}
nn,cc=A.counterexample(F,(B,),(False,),bad);assert A.resprove(nn,cc) is None
print(dict(actual_native_code_bits=len(E),native_runs=2,source_rows=rows,joint_ER_steps=len(jproof),
           global_relative_ER_steps=len(pi),wrong_mux_rejected=True,actual_repeated_NO_same_record=True))
# Unconditional extraction barrier: arbitrary prior X, later fixed false.
# Joint predicate X AND contradiction trivially refutable for SAT or UNSAT X.
for X in (F,K,enc((((0,1),),((0,0),)))):
    JX=enc(tuple(parse(X))+((),))
    n=A.width(parse(JX));C=A.clauses_int(parse(JX))
    p=A.resprove(n,C);assert p is not None and A.check_er(n,C,p)
    assert len(p)==0
print("three arbitrary-first-query joint refutations: zero resolution steps (later empty clause)")
