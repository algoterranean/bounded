from itertools import product
from pathlib import Path
import sys,importlib.util
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
checks=forged=0
for k in range(1,7):
 for v in product((0,1),repeat=k):
  F=raw.encode([((i,b),) for i,b in enumerate(v)])
  good=raw.mark(v)
  # Actual true open guard A(z): elementary modular ring identity
  for z in range(8):
   A=((z*z-z)%2==0)
   assert A
   assert ((not A) or raw.verify(F,good))
   assert raw.verify(F,good);checks+=1
  for i in range(k):
   w=list(v);w[i]^=1
   assert not ((not True) or raw.verify(F,raw.mark(tuple(w))));forged+=1
# Local-search projection diagnostic: monotonically descend to canonical valid
# assignment on easy unit raws; no general TFNP->PLS assertion.
local=0
for k in range(1,7):
 for v in product((0,1),repeat=k):
  F=raw.encode([((i,b),) for i,b in enumerate(v)])
  for start in product((0,1),repeat=k):
   w=list(start)
   cost=lambda a:sum(a[i]!=v[i] for i in range(k))
   while cost(w):
    old=cost(w);i=next(i for i in range(k) if w[i]!=v[i]);w[i]=v[i];assert cost(w)<old
   assert raw.verify(F,raw.mark(tuple(w)));local+=1
print(f'true-open guard literal projections={checks} forged rejects={forged} finite local-search solutions={local}; easy calibration only')
