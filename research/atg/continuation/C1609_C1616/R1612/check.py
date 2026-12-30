from itertools import product
from pathlib import Path
import sys,math
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark

def resolve(a,b,p):
    assert (p,0) in a and (p,1) in b
    return (a-{(p,0)})|(b-{(p,1)})

def complete(F):
    clauses=parse(F); idx=sorted({i for c in clauses for i,_ in c});
    blockers=[]; steps=0
    for bits in product((0,1),repeat=len(idx)):
        vals=dict(zip(idx,bits));a=tuple(vals.get(i,0) for i in range(width(clauses)))
        w=mark(a)
        if verify(F,w):return True,steps
        bad=next(c for c in clauses if all(vals[i]!=b for i,b in c))
        block=frozenset((i,1-vals[i]) for i in idx)
        assert set(bad)<=block;blockers.append(block);steps+=1
    for i in reversed(idx):
        blockers=[resolve(blockers[j+1],blockers[j],i) for j in range(0,len(blockers),2)]
        steps+=len(blockers)
    assert blockers==[frozenset()];return False,steps
lits=tuple(product(range(2),(0,1)))
clauses=[(x,) for x in lits]+list(product(lits,repeat=2))
pos=neg=steps=0
for cs in product(clauses,repeat=3):
    F=encode(cs);sat,s=complete(F);steps+=s
    assert sat==any(verify(F,mark(a)) for a in product((0,1),repeat=width(parse(F))))
    if sat:pos+=1
    else:neg+=1
for n in (2**k for k in range(10,30)):
    # Illustrative constants only: log2 ceiling versus log2 full arbitrary n-bit search.
    assert n>math.ceil(math.sqrt(8*n))+10*math.log2(4*n+2)
print('raw satisfiable controls',pos,'raw unsat blocker refutations',neg,'blocker/local resolution steps',steps,'fuel comparisons',20)
