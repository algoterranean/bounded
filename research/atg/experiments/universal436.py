"""L436 finite scaling/padded-code controls, not EF lower-bound evidence."""
from pathlib import Path
import sys, math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,W

def params(N):
    d=math.isqrt(N.bit_length()-1)
    return d,1<<d,1<<(d*d)
scale=0; bounds=0; valid=0
for d in range(2,33):
    for N in [1<<(d*d),(1<<((d+1)**2))-1]:
        t,m,B=params(N); assert t==d and B<=N
        assert ((1<<(d*d))==B)
        # Past the explicit cutoff all fixed-degree sample schedules fit.
        for a,C in [(1,1),(2,3),(3,5),(7,33),(12,500)]:
            logC=(C-1).bit_length()
            if d*d>=a*(d+1)+logC:
                assert C*(m+2)**a<=B
                bounds+=1
        scale+=1
# Actual marked code with high-zero padded field. Not exact width m.
for q in range(1,100):
    raw=table(q,lambda s,i,a,b:(q+1,a,b,1,1,1,0))
    marked=(1<<len(raw))+sum(int(c)<<i for i,c in enumerate(raw))
    m=1<<(marked.bit_length()-1).bit_length()
    assert marked.bit_length()<=m and raw==''.join(str((marked>>i)&1) for i in range(marked.bit_length()-1))
    assert read_table(raw) and run(raw,'')==(False,'',1) and W(raw,'0')
    # Free m-bit variable can carry this code including marker and high zeros.
    assert marked < 1<<m
    valid+=1
print('L436 scale boundary checks',scale,'fixed-clock inequality checks',bounds,'actual padded marked valid code cases',valid)
