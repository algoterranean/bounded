"""Actual raw gate examples for the minimal-subdisjunction/early-stop phenomenon.
Toy G formulas are not PA consistency encodings; that theorem uses Cook compiler.
"""
from pathlib import Path
import importlib.util,sys,itertools
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1817pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
F0=A.encode(((),));P1=A.encode((((0,1),),));wp=A.mark((1,))
assert A.verify(P1,wp)
def make_record(G,F,z):
    return (G,F,z, bool(A.parse(F) is not None and A.verify(G,z)))
def check_record(G,F,r):
    if not isinstance(r,tuple) or len(r)!=4:return False
    g,f,z,v=r
    if (g,f)!=(G,F):return False
    try:return v is True and r==make_record(G,F,z)
    except Exception:return False
def passing1(G,a):
    if not isinstance(a,tuple) or len(a)!=2:return False
    tag,v=a
    if tag=="sat":
        try:return A.verify(F0,v)
        except Exception:return False
    return tag=="neg" and check_record(G,F0,v)
def term2(G,a):
    if not passing1(G,a):return None
    # F0 has empty clause, so genuine passing reply necessarily gate record.
    _,r=a;_,_,z,_=r
    return (P1,wp,make_record(G,P1,z))
def bad2(G,t):
    return t is not None and A.verify(t[0],t[1]) and check_record(G,t[0],t[2])
cases=[];projection=0;first_only_true=second_only_false=0
for G in (A.encode(()),A.encode(((),)),P1,A.encode((((0,0),),)),A.encode((((0,1),),((0,0),))),A.encode((((0,1),(1,1)),))):
    words=[A.mark(bits) for bits in itertools.product((0,1),repeat=A.width(A.parse(G)))]
    replies=[None,("junk",None)]+[("neg",make_record(G,F0,z)) for z in words]
    for a in replies:
        b1=not passing1(G,a);b2=bad2(G,term2(G,a));assert b1 or b2
        projection+=int(b2);cases.append((b1,b2))
    first_only_true+=int(all(not passing1(G,a) for a in replies))
    second_only_false+=int(not bad2(G,term2(G,None)))
# Syntactic subset substitution: retained term may read dummy replies,
# but if its proven property is universal in them, fix a canonical dummy.
def learner(a,b):return a==0 or b==1
for a,b in itertools.product(range(2),repeat=2):
    # A hypothetical proven retained disjunction is simply always true here.
    retained=(learner(a,b) or not learner(a,b))
    assert retained
    assert learner(a,0) or not learner(a,0)
print(dict(actual_gate_reply_cases=len(cases),genuine_unsafe_projections=projection,
           unsat_gate_instances=first_only_true,dummy_second_false_instances=second_only_false,
           toy_inputs_not_PA_proof_search=True))
