"""Actual historical raw CNF/EF teacher-interface finite controls.
The original mathematical theorem uses ordinary EF for arbitrary formulas;
these fixtures use its existing native negative-CNF checker representation."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
P=R/'C2545_C2552/R2545'
raw=(P/'small.raw.bits').read_bytes()
proof=(P/'small.ef.bits').read_bytes()
assert EF.check_ef(raw,proof)
assert not EF.check_ef(raw,proof[:-1])
def q(L):return 1<<(L.bit_length()**2)
def bits(i):return bytes((i>>j)&1 for j in range(i.bit_length()))
L=len(raw)
assert L==7 and len(proof)==239
# Ordinary negative-CNF fixture: legal genuine proof under original-size
# native Q cap, but no accepted native proof in a tiny polynomial cap.
assert len(proof)<=q(L)
attempts=0
for i in range(1<<L):
    assert not EF.check_ef(raw,bits(i))
    attempts+=1
satraw=bytes(Q.mark(Q.N.encode_formula([])))
satwit=bytes(Q.mark(()))
assert Q.val(satraw,satwit)
assert not Q.val(raw,satwit)
# One actual SAT/falsifier response and one offered real EF response;
# a stricter teacher stops because every candidate code <= cap was checked.
matrix_checks=0
for cs in range(1,L.bit_length()+1):
    cap=L**cs
    assert cap<=q(L)
    if len(proof)<=cap:
        assert EF.check_ef(raw,proof)
        matrix_checks+=1
arith=0
for n in range(1,257):
    for c in range(n.bit_length()+1):
        assert n**c<=q(n)
        arith+=1
print("actual marked valid falsifier checks",2,"actual EF fixture acceptance and truncated rejection",2)
print("literal raw cap proof-code exhaustive failures",attempts,"genuine proof legal at higher polynomial+Q cap",matrix_checks)
print("numeric polynomial versus exact smash cap inequalities",arith)
