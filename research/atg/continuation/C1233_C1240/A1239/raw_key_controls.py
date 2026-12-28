"""Reconstructed prior exact raw grammar checks; C1201 native_wrapper1130 dependency lost in reset."""
from pathlib import Path
from itertools import product
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import encode_formula, raw_verify
T0=((0,True),(0,False)); T1=tuple(reversed(T0))
C0=tuple(encode_formula([T0])); C1=tuple(encode_formula([T1]))
assert C0!=C1 and len(C0)==len(C1)==24
def E(x): return C0+tuple(v for b in x for v in (C1 if b else C0))+(1,)
def decode(F):
    assert F[-1]==1 and F[:24]==C0
    assert (len(F)-1)%24==0
    return tuple({C0:0,C1:1}[F[i:i+24]] for i in range(24,len(F)-1,24))
seen=set()
for n in range(9):
    for x in product((0,1),repeat=n):
        F=E(x)
        assert len(F)==24*(n+1)+1 and decode(F)==x and F not in seen
        assert raw_verify(F[:-1],(0,)) and raw_verify(F[:-1],(1,))
        assert not raw_verify(F[:-1],())
        seen.add(F)
print(f'{len(seen)} distinct legal tautological raw keys; exact decoding and both one-bit assignments verified; empty assignment rejected.')
