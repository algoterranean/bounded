"""Finite actual raw Val test of padded lex-bit queries at isolated lengths.
No claim that toy oracle is EXP on arbitrary succinct generators."""
from pathlib import Path
from itertools import product
from math import isqrt
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
GOOD=(512,1024,2048)
def pack(F,tag,j,m):
    # Literal transparent length field for finite fixture only.
    # Raw data is paid in the input, not a generic succinct generator.
    hdr=tuple(N.bits(len(F),16))+tuple(N.bits(tag,2))+tuple(N.bits(j,16))
    q=hdr+tuple(F)
    assert len(q)<=m
    return q+(0,)*(m-len(q))
def val(x):
    z=0
    for b in x:z=2*z+b
    return z
def oracle(q):
    n=val(q[:16]);tag=val(q[16:18]);j=val(q[18:34]);F=q[34:34+n]
    assert not any(q[34+n:])
    if len(q) not in GOOD:return 1 # deliberately wrong on some other lengths
    # Fixture width <=3, actual Val requires exact width.
    W=[w for k in range(4) for w in product((0,1),repeat=k)if N.raw_verify(F,w)]
    if tag==0:return int(bool(W))
    return int(bool(W) and j<len(W[0]) and W[0][j])
fs=[[],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,False),(1,True)]],
    [[(1,True)],[(0,False),(2,False)]],[[(2,False),(2,True)]],
    [[(0,True),(0,False),(0,True)]]]
queries=checks=witnesses=negative=badgap=rawbits=0
for f in fs:
    F=tuple(N.encode_formula(f));rawbits+=len(F)
    truth=sorted(w for k in range(4) for w in product((0,1),repeat=k) if N.raw_verify(F,w))
    wlen=len(truth[0]) if truth else 0
    for m in GOOD:
        exists=oracle(pack(F,0,0,m));queries+=1
        assert bool(exists)==bool(truth);checks+=1
        if exists:
            got=tuple(oracle(pack(F,1,j,m))for j in range(wlen));queries+=wlen
            assert got==truth[0] and N.raw_verify(F,got)
            witnesses+=1
        else:
            negative+=1
            assert oracle(pack(F,0,0,768))==1;badgap+=1
print('actual raw fixtures',len(fs),'raw bits',rawbits,'isolated lengths',GOOD,
      'padded J queries',queries,'exists checks',checks,'lex witnesses',witnesses,
      'correct negatives',negative,'deliberately wrong gap answers',badgap)
# Work entirely on binary logarithms, not actual exponential history arrays.
cases=0
for m in (1<<20,1<<30,1<<40,1<<60):
    h=isqrt(m);L=m//100
    for r in (1,2,3,4):
        for k in (2,3,4):
            B=5
            # choose a polynomial stage chain, track exact binary log
            # from m being a power of two; no giant d allocated.
            p=m.bit_length()-1
            lg_last=p*k**(r-1)
            if lg_last<=h and B*h<=L:
                assert B*lg_last<=L
                cases+=1
print('sparse symbolic schedule cases',cases,'max initial good length bits',61)
