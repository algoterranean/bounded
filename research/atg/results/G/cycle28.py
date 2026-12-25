"""Small controls for G28. Run from atg with python3 -B results/G/cycle28.py."""
import sys
from itertools import product
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"baseline"/"Track_A"))
from checks import V, cnf, parse, pair, table, run

def controls():
    assert __debug__
    # Three centres, radius 1 and five coordinates. The union of balls has
    # at most 18 words. This tests the finite local rule, not the asymptotics.
    count = 0
    for c in product(range(32), repeat=3):
        v = next(x for x in range(32) if min((x^y).bit_count() for y in c)>1)
        a = format(v,"05b")
        f = cnf([[j if x=="1" else -j] for j,x in enumerate(a,1)])
        assert V(f,a) and len(f)==105
        assert all(not V(f,format(y^(1<<j),"05b")) for y in c for j in range(5))
        count += 1
    # All additive padding residues and the exact serialized lengths.
    pads = 0
    for n in range(3000,6000,3):
        s = isqrt(n//2)
        a = ''.join(str(i%2) for i in range(s))
        clauses = [[j if x=="1" else -j] for j,x in enumerate(a,1)]
        delta = (n-len(cnf(clauses)))//3
        b = delta%5
        k = (delta-6*b)//5
        assert k>=0
        f = cnf(clauses+[clauses[0]]*k+[clauses[1]]*b)
        assert len(f)==n and V(f,a) and parse(f)[1]==s
        assert len(pair(f,a))==2*n+1+s
        pads += 1
    # Fifteen-state alternative solving this family even with duplicates.
    # Input at a clause boundary, work A at cell 0. Keep a 1 on cells
    # corresponding to the first occurrences and emit on first visits.
    def token(s,i,a,b):
        if i==3:
            return (15,a,b,1,1,1,0)
        if i==0:
            return (0,a,b,2,1,1,0)
        if s<=4:
            return (s+1,a,b,2,1,1,0)
        if s==5:
            return (6 if i==2 else 9,a,b,2,1,1,0)
        if 6<=s<=11:
            if s in (6,7,9,10):
                return (s+1,a,b,2,1,1,0)
            if i==1:  # last bit of a stroke
                return (s-2,a,b,2,2,1,0)
            return (12,2,b,2,0,1,(1 if s==8 else 2) if a==0 else 0)
        if s==12:
            if a:
                return (12,a,b,1,0,1,0)
            return (13,a,b,2,1,1,0)
        return (14 if s==13 else 0,a,b,2,1,1,0)
    e = table(15,token)
    alt = 0
    for s in range(7):
        for bits in product("01",repeat=s):
            a = ''.join(bits)
            clauses = [[j if x=="1" else -j] for j,x in enumerate(a,1)]
            for k in range(3):
                f = cnf(clauses+clauses[:2]*k)
                ok,out,time = run(e,f)
                assert ok and out==a and time<=2*len(f)+2
                alt += 1
    print("G28 finite controls",count,pads,alt)

if __name__=="__main__":
    controls()
