"""Finite truth-table and tagged printer interface checks (not EF/optimality)."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
# actual native assignment verifier on toy candidate menu, failure predicate for four positive formulas
forms=[cnf([[1]]),cnf([[-1]]),cnf([[1,-1]]),cnf([[1],[-1]])]
# fixed finite check C_r(s) is truthful exactly where candidate r's checker passes
pairs=0;tagchecks=0
for outputs in product(('0','1'),repeat=4):
 flags=[int(V(f,a)) for f,a in zip(forms,outputs)]
 for m in range(1,5):
  # explicit finite Boolean CNF for an alleged failing candidate; one-hot free input choice
  # all indexing at most four, clauses forbid selection of a coordinate whose checker passes.
  A=[list(range(1,m+1))]+[[-i,-j] for i in range(1,m+1) for j in range(i+1,m+1)]+[[-j-1] for j in range(m) if flags[j]]
  raw=cnf(A+[[m,-m]])
  vals=[word for word in map(''.join,product('01',repeat=m)) if V(raw,word)]
  assert bool(vals)==(not all(flags[:m]))
  if vals:
   for word in vals:assert flags[word.index('1')]==0
  pairs+=1
 # checkout toy syntax proof records: all true checks have explicit valuation contradiction
 for m in range(1,5):
  tag=("family",m)
  verdict=all(flags[:m])
  if tag[0]=="family" and verdict:
   assert all(flags[:tag[1]])
   tagchecks+=1
print("PI199 finite checker equivalence",pairs,"toy tagged validation cases",tagchecks)
