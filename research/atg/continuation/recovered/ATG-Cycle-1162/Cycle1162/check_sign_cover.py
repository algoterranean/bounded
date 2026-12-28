from collections import Counter
from functools import cmp_to_key
from itertools import product,combinations
from math import gcd,comb
from random import Random

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def ray(v):
    g=gcd(abs(v[0]),abs(v[1])); assert g
    return (v[0]//g,v[1]//g)
def half(v): return 0 if v[1]>0 or (v[1]==0 and v[0]>0) else 1
def angle_cmp(a,b):
    ha,hb=half(a),half(b)
    if ha!=hb: return -1 if ha<hb else 1
    cr=a[0]*b[1]-a[1]*b[0]
    return -1 if cr>0 else 1 if cr<0 else 0
def sign(x): return (x>0)-(x<0)
def trinary(norms,p): return tuple(sign(dot(n,p)) for n in norms)
def binary(norms,p): return tuple(int(dot(n,p)>0) for n in norms)

def exact_reps(norms):
    # Exact arrangement representatives in R^2, including all boundary rays.
    rays=set()
    for a,b in norms:
        if (a,b)!=(0,0):
            rays.add(ray((-b,a)));rays.add(ray((b,-a)))
    if not rays: return [(0,0),(1,0)]
    rs=sorted(rays,key=cmp_to_key(angle_cmp))
    out=[(0,0)]+rs
    for i,a in enumerate(rs):
        b=rs[(i+1)%len(rs)]
        x=(a[0]+b[0],a[1]+b[1])
        if x==(0,0): x=(-a[1],a[0])
        out.append(x)
    return out

rng=Random(1162)
cover=0;prefix=0;scaling=0;bound=0
for _ in range(240):
    norms=[(rng.randint(-4,4),rng.randint(-4,4)) for _ in range(rng.randint(1,12))]
    reps=exact_reps(norms)
    ts={trinary(norms,p) for p in reps};bs={binary(norms,p) for p in reps}
    assert len(ts)<=sum(comb(2*len(norms),j) for j in range(3))
    bound+=1
    for p in product(range(-13,14),repeat=2):
        assert trinary(norms,p) in ts
        assert binary(norms,p) in bs
        cover+=2
    old={()}
    for j in range(1,len(norms)+1):
        feasible={binary(norms[:j],p) for p in exact_reps(norms[:j])}
        generated={u+(b,) for u in old for b in (0,1) if u+(b,) in feasible}
        assert generated==feasible
        prefix+=len(old)*2
        old=generated
    assert old==bs
    for p in reps:
        q=(7*p[0],7*p[1])
        assert binary(norms,q)==binary(norms,p)
        scaling+=1

repairs=0
for n in range(1,10):
    centers=[tuple(rng.getrandbits(1) for j in range(n)) for _ in range(8)]
    for c in centers:
        for k in range(min(n,4)+1):
            covered=set()
            for r in range(k+1):
                for I in combinations(range(n),r):
                    y=tuple(x^(j in I) for j,x in enumerate(c))
                    assert sum(x!=z for x,z in zip(c,y))==r
                    covered.add(y);repairs+=1
            assert len(covered)==sum(comb(n,i) for i in range(k+1))
equality=0
for i,j in product(range(-128,129),repeat=2):
    val=dot((1,i,i*i),(1-j*j,2*j,-1))
    assert val==1-(i-j)**2
    assert (val>0)==(i==j)
    equality+=2
# Fixed rank-one signed 2x3 matrix chart. Parameters can be replaced by
# signs for this particular monomial family, including zero.
chart=0;patterns=set()
for u in product((-1,0,1),repeat=2):
    for v in product((-1,0,1),repeat=3):
        a=tuple(int(x*y>0) for x in u for y in v)
        patterns.add(a)
        for t in (1,3,7):
            b=tuple(int((t*x)*(t*y)>0) for x in u for y in v)
            assert a==b
            chart+=1
print('Exact planar coverage controls:',cover)
print('Prefix branch tests:',prefix)
print('Positive scaling controls:',scaling)
print('Arrangement bound instances:',bound)
print('Exact Hamming repair counts:',repairs)
print('Integer rank-three equality chart controls:',equality)
print('Rank-one sign chart controls:',chart,'patterns:',len(patterns))
print('Total finite controls:',cover+prefix+scaling+bound+repairs+equality+chart)
