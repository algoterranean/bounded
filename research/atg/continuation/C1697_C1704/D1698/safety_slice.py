"""Actual finite native soundness-slice and protected proof package controls."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("sound1698",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
A=Q.A;enc,mark,parse,verify=Q.enc,Q.mark,Q.parse,Q.verify
F0=enc((((0,0),),((0,1),)))
F1=enc((((0,0),(0,1)),))
# Tiny actual finite selector-domain version of general bounded slice.
# Interpret selector s=0 as F0, s=1 as F1, witness bit x.
E,run,q=Q.literal_lookup(((F0,1),(F1,0)))
assert run(F0)[0] and not run(F1)[0]
# Bad=actual accepted selector AND actual Val of its chosen F.
# Both positive cases forbidden: if s=0, raw F0 contradictory;
# if s=1, actual machine rejects.
C=[frozenset((1,2)),frozenset((1,-2)),frozenset((-1,))]
for s,x in product((0,1),repeat=2):
    F=F1 if s else F0
    semantic=run(F)[0] and verify(F,mark((x,)))
    prop=all(any((s,x)[abs(l)-1]==int(l>0) for l in c) for c in C)
    assert prop==semantic
pi=A.resprove(2,C);assert pi and A.check_er(2,C,pi)
# Standard-sound certificate package checks exact slice proof & real accept.
def package(F,E0,C0,pi0):
    if tuple(E0)!=E or C0!=C:return False
    if F not in (F0,F1):return False
    if not A.check_er(2,C0,pi0):return False
    return run(F)[0]
assert package(F0,E,C,pi) and not package(F1,E,C,pi)
assert not package(F0,E,C,[])
# Wrong machine accepts both; correct corresponding Bad becomes SAT.
Ee,rr,qq=Q.literal_lookup(((F0,1),(F1,1)))
assert rr(F1)[0] and verify(F1,mark((1,)))
Cwrong=C[:-1];assert A.resprove(2,Cwrong) is None
assert not package(F0,Ee,Cwrong,pi)
# Positive accepted slice restricted to actual F0 gives exact original
# raw clauses: unit x and not x, independently checked resolution.
restr=[frozenset(l for l in c if abs(l)!=1) for c in C if -1 not in c]
assert restr==[frozenset((2,)),frozenset((-2,))]
p0=A.resprove(2,restr);assert p0 and A.check_er(2,restr,p0)
# Code length and elapsed are different resources: augment unreachable
# states while preserving actual original same raw sign/first terminal.
N=Q.N;oldq,rows=N.parse(E,5)
extra=32;newq=oldq+extra
def rebase(r):return N.Row(r.dest if r.dest<oldq else newq+(r.dest-oldq),r.actions)
r0=tuple(rebase(r) for r in rows)
actions=(0,)*5+(1,)+(1,)*5
r1=r0+tuple(N.Row(newq+1,actions) for _ in range(extra*972))
En=N.serialize(r1,newq,5);assert N.parse(En,5)==(newq,r1)
for F in (F0,F1):
    M=N.Machine(F[:-1],5,newq,lambda s,a,w:r1[N.scan_index(s,a,w)])
    sign,t=run(F)
    assert M.run(len(F)+1)==newq+int(not sign) and M.t==t
# Original compact one-hot row width contains code-state dimension q;
# q may grow while physical t unchanged. Compare shape contributions.
print(dict(code_bits=len(E),padded_code_bits=len(En),wrong_code_bits=len(Ee),
           actual_native_runs=13,semantic_slice_controls=4,
           slice_resolution_rows=len(pi),restricted_resolution_rows=len(p0),
           actual_accept_package_controls=4,extra_unreachable_states=extra))
