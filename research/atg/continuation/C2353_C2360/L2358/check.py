from itertools import product
from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
checks=0;all_unsafe=0;safe=0;vchecks=0
for bits in range(2,11):
 N=1<<bits
 keys=range(N)
 # Toy verifier accepts a false assertion exactly if the short purported proof
 # equals the public key. Each *fixed* proof guesses with prob 1/N; adaptive
 # term could also read key directly, so this toy is explicitly not adaptively secure.
 for a in range(bits+1):
  allowed=range(1<<a)
  bad={k for k in keys if any(k==p for p in allowed)}
  assert len(bad)==len(allowed) and len(bad)<=len(allowed)*1
  if a<bits:
   assert len(set(keys)-bad)>0;safe+=1
  else:
   assert bad==set(keys);all_unsafe+=1
  checks+=1
 # Generic finite union across fixed lists/multiple terms, independent of correlations.
 for shift in (0,1,2,3):
  for a in range(bits):
   allowed=range(1<<a)
   bad={k for k in keys if any(k in (p,(p+shift)%N) for p in allowed)}
   assert len(bad)<=2*len(allowed);checks+=1
# Actual independently verified literal witness fixture, without claiming cryptographic proof.
for bits in range(1,7):
 for k in range(1<<bits):
  v=tuple((k>>i)&1 for i in range(bits));F=raw.encode([((i,b),) for i,b in enumerate(v)])
  for a in range(bits):
   w=list(v);w[a]^=1
   assert raw.verify(F,raw.mark(v)); assert not raw.verify(F,raw.mark(tuple(w)))
   vchecks+=2
print(f'finite union tests={checks} nonempty safe key cases={safe} full correlated escape cases={all_unsafe} actual raw Val tests={vchecks}; toy not adaptive security')
