from itertools import product,permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,verify,mark
# Tiny actual raw CNFs by excluding every prohibited assignment.
def raw_for(permutation,y,j,b):
    n=(len(permutation)-1).bit_length();clauses=[]
    for bits in product((0,1),repeat=n):
        x=sum(v<<k for k,v in enumerate(bits))
        if not (permutation[x]==y and bits[j]==b):clauses.append(tuple((k,1-bits[k]) for k in range(n)))
    clauses+= [((k,0),(k,1)) for k in range(n)]
    return encode(tuple(clauses))
checks=orders=0
for perm in permutations(range(4)):
    for y,j in product(range(4),range(2)):
        keys=[raw_for(perm,y,j,b) for b in (0,1)]
        witnesses=[[a for a in product((0,1),repeat=2) if verify(F,mark(a))] for F in keys]
        assert len(witnesses[0])+len(witnesses[1])==1
        sat=next(i for i,w in enumerate(witnesses) if w);unsat=1-sat
        assert (perm.index(y)>>j)&1==sat
        # Fixed constant-YES candidate: actual passing nonfinal key must be SAT.
        allowed=[order for order in ((0,1),(1,0)) if witnesses[order[0]] and not witnesses[order[1]]]
        assert allowed==[(sat,unsat)];orders+=1
        # Actual disjoint conjunction has no assignment.
        assert not any(verify(keys[0],mark(a)) and verify(keys[1],mark(b)) for a,b in product(product((0,1),repeat=2),repeat=2));checks+=1
# All-but-one known positive factors in a jointly false conjunction forces remaining false.
joint=0
for m in range(1,7):
    for vals in product((False,True),repeat=m):
        if all(vals):continue
        for j in range(m):
            if all(vals[k] for k in range(m) if k!=j):assert not vals[j];joint+=1
print('actual raw inverse-bit pairs',checks,'unique terminal order controls',orders,'joint specialization controls',joint)
