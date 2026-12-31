"""Actual local native append, scratch rewind, seal and wipe; not SAT core."""
from pathlib import Path
import sys
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3337_C3344'/'A3337'))
from witness import local,tok
cases=steps=written=sealed=rebinds=0
for mx in range(1,9):
    for c in range(1,mx+1):
        for n in range(6):
            for bits in product(range(2),repeat=n):
                suffix=tok(0)+tok(3)+tok(4)*c+tok(5)+tok(1)
                a=[2]+[1]*c+[0]*(127-c)
                b=[2]+[0]*c+[1]*(mx-c)+[2]+list(bits)+[2]+[0]*(125-mx-n)
                assert len(a)==len(b)==128
                base=mx+n+2; h0=c+1;h1=base;state=('toend',);wrote=0
                while state!=('call_start',):
                    d,act=local(state,3,a[h0],b[h1]);sa,sb,im,m0,m1,out=act
                    assert im==1 and out==0
                    if state[0]=='put':
                        assert h1==base+wrote and b[h1]==(2 if wrote==0 else 0)
                        assert sb==suffix[wrote]
                        wrote+=1;written+=1
                    if state[0]=='seal':
                        assert h1==base+len(suffix) and b[h1]==0 and sb==2
                        assert tuple(b[base:h1])==suffix
                        sealed+=1
                    a[h0]=sa;b[h1]=sb
                    h0=max(0,h0+m0-1);h1=max(0,h1+m1-1);state=d;steps+=1
                    assert tuple(b[mx+2:base])==bits
                    assert b[:mx+2]==[2]+[0]*c+[1]*(mx-c)+[2]
                assert wrote==len(suffix) and h0==0 and h1==mx+1 and not any(a)
                assert tuple(b[base:base+wrote])==suffix and b[base+wrote]==2 and not any(b[base+wrote+1:])
                # Rebind to the combined actual bit word, ignoring the old delimiter:
                combined=tuple(bits)+tuple(suffix)
                expected=[2]+[0]*c+[1]*(mx-c)+[2]+list(combined)+[2]
                expected += [0]*(len(b)-len(expected))
                assert b==expected
                rebinds+=len(b)
                cases+=1
assert tuple(tok(0)+tok(3)+tok(4)+tok(5)+tok(1))==tuple(map(int,'000011100101001'))
print(f'actual local append/wipe fixtures {cases}; transitions {steps}; exact written payload bits {written}; seals {sealed}; full rebound physical cells {rebinds}; first negative-unit literal 000011100101001')
