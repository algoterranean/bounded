import sys
from pathlib import Path
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify

def cap(b,M,bits):
    a=min(1,M)
    for bit in bits:
        a=min(M,a*a*(b if bit else 1))
    return a

checks=0
for b,M,d in product(range(13),range(22),range(64)):
    bits=[int(c) for c in bin(d)[2:]]
    for pad in (0,3):
        assert cap(b,M,[0]*pad+bits)==min(M,b**d)
        checks+=1
for d in [0,1,2,3,1024,2**1000+1]:
    for n,t in [(0,1),(17,21),(1024,10001),(32,0)]:
        bits=[int(c) for c in bin(d)[2:]]
        a=cap(n+2,t+1,bits)
        assert (t<=a)==(True if d>10000 else t<=(n+2)**d)
        checks+=1
# Same legal marked/raw CNF verifier as original C1130.
F=encode_formula([[(0,True)],[(0,False)]])
assert not any(raw_verify(F,w) for w in product((0,1),repeat=1))
G=encode_formula([[(0,True)]])
assert raw_verify(G,[1])
print('exact saturated binary clock checks',checks,'including 1001-bit exponents; actual historical raw CNF positive and negative fixture controls pass')
