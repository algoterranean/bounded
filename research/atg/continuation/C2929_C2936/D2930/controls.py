"""Actual raw stage circuit/witness packing; clipped PowLE (ROOT1700 convention)."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2537_C2544/R2537'),str(B/'C2001_C2008/G2004')]
import native_prefix as R
import packed_q as Q
N=Q.N

def powle(L,n,d):
    assert min(L,n,d)>=0
    if d>=L.bit_length():return True
    v=min(L,1)
    for _ in range(d):v=min(L,(n+2)*v)
    return v==L
count=0
for L in range(129):
    for n in range(9):
      for d in range(11):
        assert powle(L,n,d)==(L<=(n+2)**d); count+=1
# Immediate branch over actual stage-size lengths m^k, without creating
# exponential integer or padding word. A finite control, not asymptotic proof.
for m in (128,256,1024):
  for k in (1,2,3,5,8):
    assert (m**k).bit_length()<=m and powle(m**k,0,m)
print('literal capped length comparisons',count,'plus 15 immediate branch controls')

def pad(raw,stage):
    assert len(raw)<=stage
    return (1,)*len(raw)+(0,)*(stage-len(raw))+tuple(raw)+(0,)*(stage-len(raw))
def circuit_eq(target):
    # actual const/NAND gates, fixed padded width; explicit wire list
    gates=[];n=len(target)
    def nand(a,b):
        gates.append((a,b));return n+len(gates)-1
    xs=[i if bit else nand(i,i) for i,bit in enumerate(target)]
    y=xs[0]
    for x in xs[1:]:
        z=nand(y,x);y=nand(z,z)
    return gates,y
def run(gates,out,bits):
    vals=list(bits)
    for a,b in gates:
        assert a<len(vals) and b<len(vals)
        vals.append(1-(vals[a]&vals[b]))
    return vals[out]
# All legal historical raw words of len≤15 have either width 0 or one x0
# unit; only positive x0 needs output1. Header prevents padding ambiguity.
stage=15
target=pad(N.encode_formula([[(0,1)]]),stage)
gates,out=circuit_eq(target);truth=0;legal=0
for n in range(stage+1):
  for raw in product((0,1),repeat=n):
    try:rows=R.parse_raw(bytes(raw)+(b'\x01'))
    except ValueError:continue
    legal+=1
    w=max((abs(l) for row in rows for l in row),default=0)
    assert w<=1
    positive=any(N.raw_verify(raw,b) for b in product((0,1),repeat=w))
    ans=(run(gates,out,pad(raw,stage)),)[:w]
    assert N.raw_verify(raw,ans)==positive
    truth+=positive
print('actual padded Search-SAT const/NAND circuit',len(gates),'gates',legal,'actual legal native raw formulas checked',truth,'SAT')
