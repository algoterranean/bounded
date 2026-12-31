"""Finite arithmetic and actual historical clipped-clock/unary packet controls.
Not a simulation of nonstandard cut existence or of the full O compiler.
"""
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
# Actual finite inequalities proving cutoff spectrum. The external cut I
# itself is not instantiated by a bounded finite interval.
upper=lower=closure=0
for b in range(0,9):
    for k in range(0,9):
        for x in range(0,(1<<b)+1):
            assert x**k<=1<<(b*k)
            upper+=1
        assert ((1<<k)<=(1<<b)) == (k<=b)
        lower+=1
for x in range(2,8):
    for k in range(1,5):
        for l in range(1,5):
            assert (x**k)**l == x**(k*l)
            assert x**k*x**l == x**(k+l)
            closure+=2
print('exact finite spectrum upper/lower and paid composition controls',upper,lower,closure)

# Actual historical clock format: a cap endpoint at x^k passes, at x^k+1
# has no timely clock. Here direct physical clock and unary length words;
# no assumption that an O-positive receipt has been constructed.
clock=unary=reject=0
for x in range(2,9):
    for k in range(1,6):
        t=x**k
        if t>4096: continue
        w=Q.mark(bytearray([1])*t)
        raw=Q.unmark(w); assert raw is not None and len(raw)==t
        unary+=1
        c=Q.pack_clock(x-2,t,k)
        assert Q.check_clock(x-2,t,k,c)
        clock+=1
        t2=t+1
        v=1;bad=bytearray(Q.hot(t2+1,v))
        for i in range(k):
            v=min(t2,x*v);bad.extend(Q.hot(t2+1,v))
        bad.append(1)
        assert not Q.check_clock(x-2,t2,k,bad)
        reject+=1
print('historical physical unary caps, clipped deadline accepts/rejects',unary,clock,reject)
