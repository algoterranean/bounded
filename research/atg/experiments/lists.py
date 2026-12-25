"""PI-21 trie targets, mask sensitivities and PI-23 simultaneous affine images."""
from pathlib import Path
import sys, json
from itertools import product, permutations
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf, V, parse
pool=[cnf(x) for x in ([[1]],[[-1]],[[1,-1]],[[2]],[[-2]],[[]],[])]
pool+=['101','000','111']
items=list(product(pool,['00','01','10','11']))
def good(F,a):
    try: M=parse(F)[1]
    except ValueError: return False
    return V(F,a[:M])
trie_cases=0
for records in product(items,repeat=3):
    # Build only requested paths. Transitions depend on direct prefix tests.
    for F in sorted(set(x for x,a in records if good(x,a))):
        chosen=''
        for j,b in enumerate(F):
            nextword=next(x for x,_ in records if len(x)==len(F) and x[:j]==chosen[:j] and x[j]==b)
            chosen=nextword
        assert chosen==F
        a=next(y for x,y in records if x==chosen and good(chosen,y))
        assert good(F,a)
        trie_cases+=1
# Boolean outputs on two 2-bit slots, all choices of overwrite maps
# prescribed by that original output. Any changing second overwrite
# either changes f at the original point or g computed with the first edit.
hybrids=0
for code in range(256):
    # two possible values of the first slot and four of the second
    def f(x,y): return code>>(4*x+y)&1
    for targets in product(range(2),repeat=2):
        def g(x,y): return f(targets[f(x,y)],y)
        for x,y,mask in product(range(2),range(4),range(1,4)):
            after=f(targets[f(x,y)],y^mask)
            if g(x,y)!=after:
                assert f(x,y)!=f(x,y^mask) or g(x,y)!=g(x,y^mask)
            hybrids+=1
# A 3-dimensional binary simplex generator has weight 4.
# Retain each one-bit payload as an equation. New pins follow a feasible
# point. Test every ordering of 3 distinct pins and every requested word.
def transpose(u):
    v=0
    for j in range(7):
        if u>>j&1: v^=j+1
    return v
allwords=[transpose(u) for u in range(128)]
stages=0
for order in permutations(range(7),3):
    for target,pin_word in product(range(8),repeat=2):
        possible=set(range(128))
        for j,bit in enumerate(order):
            possible={u for u in possible if (u>>bit&1)==(pin_word>>j&1)}
            assert {allwords[u] for u in possible}=={v for v in range(8) if (v^target)%2**j==0}
            possible={u for u in possible if (allwords[u]^target)%(2**(j+1))==0}
            assert len(possible)==2**(7-2*(j+1))
            stages+=1
print(json.dumps(dict(trie_answers=trie_cases,hybrids=hybrids,affine_stages=stages),indent=2))
