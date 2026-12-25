#!/usr/bin/env python3
"""Actual raw native suffix selection controls for sparse adversarial errors."""
from itertools import product
import random
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"baseline"/"Track_A"))
from checks import cnf, parse, V
C8=cnf([[1,-1]])
C11=cnf([[1,-1,1]])
BLOCK=(C8+C11,C11+C8)
assert len(BLOCK[0])==len(BLOCK[1])==57 and BLOCK[0]!=BLOCK[1]

def pad(F,s,L):
    r=(L-57*len(s)-len(F))//3
    assert L-57*len(s)-len(F)==3*r and r>=77
    b=3*r%8
    a=(r-11*b)//8
    assert a>=0
    G=F+C8*a+C11*b+"".join(BLOCK[int(c)] for c in s)
    assert len(G)==L
    parse(G)
    return G

def sat(F):
    _,m=parse(F)
    return any(V(F,"".join(x)) for x in product("01",repeat=m))

rng=random.Random(779)
forms=[cnf(x) for x in ([],[[]],[[1]],[[-1]],[[1],[-1]],[[1,-1]],[[3,2],[-3]])]
forms += [cnf([[rng.choice([-3,-2,-1,1,2,3]) for _ in range(rng.randrange(4))]
               for _ in range(rng.randrange(4))]) for _ in range(30)]
forms=list(dict.fromkeys(forms))
seedcases=checks=majcases=0
for k in range(1,7):
    seeds=["".join(x) for x in product("01",repeat=k)]
    L=max(map(len,forms))+57*k+231
    assert L%3==0
    images={s:{F:pad(F,s,L) for F in forms} for s in seeds}
    image_union=set()
    for s,D in images.items():
        assert image_union.isdisjoint(D.values())
        image_union.update(D.values())
        for F,G in D.items():
            _,orig=parse(F)
            _,new=parse(G)
            for bits in product("01",repeat=new):
                a="".join(bits)
                assert V(G,a)==V(F,a[:orig])
                checks+=1
    vals={G:sat(G) for G in image_union}
    allwords=sorted(image_union)
    for _ in range(30):
        EC=set(rng.sample(allwords,rng.randrange(2**k)))
        good=[s for s in seeds if EC.isdisjoint(images[s].values())]
        assert good
        s=good[0]
        for F,G in images[s].items():
            assert (vals[G] ^ (G in EC))==sat(F)
        seedcases+=1
        if len(EC)<2**(k-1):
            for F in forms:
                votes=[vals[images[s][F]] ^ (images[s][F] in EC) for s in seeds]
                assert (sum(votes)>len(seeds)//2)==sat(F)
            majcases+=1
print(f"sparse779 PASS: {checks:,} assignment restrictions; {seedcases} arbitrary error sets; {majcases} majority controls")
