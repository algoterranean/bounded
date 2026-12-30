from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
def exact_root(m,q):
 lo,hi=0,m
 while lo<=hi:
  x=(lo+hi)//2
  val=x**(q+1)
  if val==m:return x
  if val<m:lo=x+1
  else:hi=x-1
 return None
checks=0
for q in range(1,7):
 for n in range(1,80):
  m=n**(q+1)
  assert exact_root(m,q)==n
  if n>1: assert exact_root(m-1,q) is None
  checks+=1
# Finite illustrative predicate L_diag: contains exactly one length-m string, alternating bits.
# Unlike the conditional L in the theorem, this diagnostic L is easy; no hardness evidenced.
total=0; rejected=0
for q in (1,2,3):
 for n in (1,2,3):
  m=n**(q+1)
  v=tuple(i%2 for i in range(m)); C=[((i,b),) for i,b in enumerate(v)]
  F=raw.encode(C);assert raw.verify(F,raw.mark(v))
  total+=1
  for i in range(m):
   bad=list(v);bad[i]^=1
   assert not raw.verify(F,raw.mark(tuple(bad)))
   rejected+=1
  assert exact_root(len(v),q)==n
# Honest substructure support finite index model; not evidence for nonstandard model.
for k in range(1,15):
 H=set(range(k));J=set(range(k+1))
 assert H<J and k in J and k not in H
print("exact powers",checks,"raw total fixture",total,"forged witness rejects",rejected,"nested finite roster checks",14)
