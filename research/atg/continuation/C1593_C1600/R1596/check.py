from itertools import product
from fractions import Fraction
from pathlib import Path
import sys,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,verify,mark
rng=random.Random(1596); checks=0; menus=0; arithmetic=0; exclusions=0
for v in range(1,6):
    S=list(product((0,1),repeat=v))
    systems=set()
    for row in S:
        for b in (0,1):
            fiber=tuple(x for x in S if sum(i*j for i,j in zip(row,x))%2==b)
            assert len(fiber) in (0,2**v,2**(v-1));systems.add(fiber);checks+=1
    # two-equation intersections (including dependent/inconsistent rows)
    for f,g in product(tuple(systems),repeat=2):
        ss=set(f)&set(g)
        assert len(ss) in (0,2**v,2**(v-1),2**max(0,v-2));checks+=1
    large=[set(f) for f in systems if len(f)*2>=len(S)]
    M=[rng.choice(S) for _ in range(20*v)]
    assert all(set(M)&f for f in large);menus+=1
for q in (2,4,8,9,16):
    for a,b in product(range(q),repeat=2):
        counts=[sum((a*x+b*y)%q==r for x,y in product(range(q),repeat=2)) for r in range(q)]
        nz=[x for x in counts if x];assert len(set(nz))==1 and Fraction(nz[0],q*q)==Fraction(1,len(nz));arithmetic+=1
for v in range(2,8):
    S=list(product((0,1),repeat=v));M=S[:len(S)//4]
    taut=tuple(((j,0),(j,1)) for j in range(v))
    exc=tuple(tuple((j,1-a[j]) for j in range(v)) for a in M)
    K=encode(taut+exc)
    assert all(verify(K,mark(x))==(x not in M) for x in S)
    assert sum(verify(K,mark(x)) for x in S)==len(S)-len(M);exclusions+=len(S)
print('affine checks',checks,'menus',menus,'prime-power fiber checks',arithmetic,'actual raw exclusion assignments',exclusions)
