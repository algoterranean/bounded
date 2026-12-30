"""Independent expected triangle charge CNF, no producer import."""
import json,sys
from itertools import product
for path in sys.argv[1:]:
 p=json.load(open(path)); assert p['n']==3 and p['n_input']==10
 edges=((0,1),(0,2),(1,2)); expected=[]
 for mod,off,width,guard in [(2,2,1,1),(3,5,2,-1)]:
  for v in range(3):
   inc=[(j,1 if u==v else -1) for j,(u,w) in enumerate(edges) if v in (u,w)]
   ids=tuple((off+j*width+b) for j,_ in inc for b in range(width))
   for bits in product((0,1),repeat=len(ids)):
    A=dict(zip(ids,bits))
    zs=[sum(2**b*A[off+j*width+b] for b in range(width)) for j,_ in inc]
    good=all(z<mod for z in zs) and sum(s*z for z,(_,s) in zip(zs,inc))%mod==(v==0)
    if not good:expected.append(frozenset([guard]+[-i if A[i] else i for i in ids]))
 actual=[frozenset(c) for c in p['cnf']]
 assert sorted(map(sorted,expected))==sorted(map(sorted,actual))
 print(f"Independent literal triangle source clauses match {path}: {len(actual)}")
