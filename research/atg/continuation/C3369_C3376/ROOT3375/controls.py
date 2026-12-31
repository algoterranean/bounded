from pathlib import Path
import sys,random
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
import native_wrapper1130 as N

def target(g,n): return g+(n%24-g%24)%24

def pad(F,g):
    n=len(F); t=target(g,n)
    assert n<=t and (t-n)%24==0
    return F+N.encode_formula([[(0,True),(0,False)]])*((t-n)//24)

rng=random.Random(3375)
count=val=0
for w in range(1,5):
    for i in range(24):
        # Existing raw variable 0 and largest variable ensure appended taut
        # uses the same original width.
        F=N.encode_formula([[(0,bool(i%2))],[(w-1,bool(i%3))]]+
             [[(rng.randrange(w),bool(rng.randrange(2))) for _ in range(1+i%3)]
              for _ in range(i%5)])
        n=len(F)
        for g in (max(n,32),max(n,61),max(n,125)):
            P=pad(F,g)
            assert len(P)==target(g,n)
            for bits in product((0,1),repeat=w):
                assert N.raw_verify(P,bits)==N.raw_verify(F,bits)
                val+=1
            count+=1
print('actual raw residue padding',count,'Val equalities',val)
scale=0
for l in (4,16,64,256):
    for k in range(1,6):
        for c in range(1,5):
            for C in (1,2,4):
                assert C*l**(k*c)<=l**(k*c+1)
                scale+=1
print('QP log-scale absorption',scale)
grid=0
for a in (2,3,11,17,101,997):
    for j in range(5):
        g=a**(2**j)
        assert a**(2**(j+1))==g*g
        for r in range(0,24,3):
            t=target(g,r)
            assert g<=t<g+24 and t%24==r
            grid+=1
print('dyadic grid/residue labels',grid)
