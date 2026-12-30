"""Reconstructed literal CNF fixture checks; not replayed after reset."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C1201"))
from native_wrapper1130 import encode_formula, raw_verify

def fixture(t, i):
    C = (((0,False),(0,False)), ((0,False),(0,True)))
    F = encode_formula([C[(i>>j)&1] for j in range(t)])
    assert len(F)==24*t and raw_verify(F,[0]) and not raw_verify(F,[]) and not raw_verify(F,[0,0])
    return F
controls = 0
for B in range(2,513):
    t=(B+1).bit_length(); c=24*t+3; m=B//c+1
    assert m<=2**t and (m-1)*c<=B<m*c
    F=[fixture(t,i) for i in range(m)]
    assert len(set(F))==m
    for i in range(m):
        T=set(F[:i]+F[i+1:])
        assert len(T)*c<=B
        assert next(f for f in F if f not in T)==F[i]
        controls += 1
print(f'{controls} sharp weighted support and literal raw-CNF controls')
