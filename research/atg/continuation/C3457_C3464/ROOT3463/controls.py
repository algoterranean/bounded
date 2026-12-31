"""Exact historical literal local seal/wipe rows, arbitrary prepared state20.
Physical output lane prior bits simulated and checked against literal output
action; not a full source SAT decision or arbitrary-model induction proof."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3337_C3344'/'A3337'))
from witness import local
cases=rows=preserved=oldbits=0
for mx in range(1,9):
    for r in range(1,mx+1):
        for c in range(1,r+1):
            for k in range(4):
                for F in product(range(2),repeat=k):
                    for a in range(1,4):
                        B=[0]*(a-1)+[1]
                        tape0=[2]+[1]*c+[0]*(63-c)
                        tape1=[2]+[0]*r+[1]*(mx-r)+[2]+list(F)+B
                        end=len(tape1)
                        tape1 += [0]*(64-len(tape1))
                        original=tape1[:]
                        h0=c+1;h1=end;s=('seal',)
                        out=[(j+r)%2 for j in range(r)]
                        before=out[:]
                        while s!=('qbackcall',):
                            d,act=local(s,3,tape0[h0],tape1[h1])
                            u,v,im,m0,m1,emit=act
                            assert im==1 and emit==0
                            tape0[h0]=u;tape1[h1]=v
                            h0=max(0,h0+m0-1);h1=max(0,h1+m1-1)
                            s=d;rows+=1
                        assert h0==0 and h1==end-1 and not any(tape0)
                        assert tape1==original[:end]+[2]+original[end+1:]
                        assert out==before
                        cases+=1;preserved+=len(tape1);oldbits+=len(before)
print(f'exact prepared seal/wipe cases {cases}; physical local transitions {rows}; sealed query cells {preserved}; retained prior output bits {oldbits}')
