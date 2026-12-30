"""Concrete actual old capped clock and symbolic double-exponential growth checks."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2001_C2008/G2004'))
import packed_q as Q
count=0; maxratio=0
for n in range(1,9):
    for d in range(1,16):
        for tau in (1,2,3,7,15,30,63):
            good=tau<=(n+2)**d
            if good:
                W=Q.pack_clock(n,tau,d)
                assert Q.check_clock(n,tau,d,W)
                assert len(W)==(d+1)*(tau+1)+1
                maxratio=max(maxratio,(n+2)**d//len(W));count+=1
# d can be much greater than elapsed yet paid physical W polynomial d,tau.
for d in (32,64,128,256,512,1024):
    tau=7;n=5;W=Q.pack_clock(n,tau,d)
    assert Q.check_clock(n,tau,d,W) and len(W)==(d+1)*(tau+1)+1
    count+=1
# symbolic exponent-coordinate comparisons, do not allocate giant strings
comp=0
for r in range(4,25):
    m=2**r
    for C in range(1,r+1):
        assert m**C <= 2**m
        for k in range(1,min(100,m)+1):
            # b_C^k≤b_(C+1) iff k 2^(m^C)≤2^(m^(C+1)).
            gap=m**(C+1)-m**C
            assert k.bit_length() <=gap
            comp+=1
print(f"PASS {count} actual packed capped clocks ({(1024+1)*(7+1)+1} bits at d=1024,tau=7); max small-case full-clock/layout ratio {maxratio}; {comp} symbolic growth comparisons.")
