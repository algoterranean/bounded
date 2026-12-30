from pathlib import Path
import importlib.util,sys,itertools
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
def prefix(F,bits):
 C=raw.parse(F);return raw.encode(list(C)+[((i,b),) for i,b in enumerate(bits)])
def terminal(F,m,cap):
 for t,b in enumerate(itertools.product((0,1),repeat=m),1):
  if t>cap:return None,t
  if raw.verify(F,raw.mark(b)):return True,t
 return False,1<<m
def trial(F,m,cap):
 p=[];sign,t=terminal(F,m,cap)
 if sign is None:return False,F
 assert sign
 for i in range(m):
  Q=prefix(F,p+[0]);sign,t=terminal(Q,m,cap)
  if sign is None:return False,Q
  p.append(0 if sign else 1)
  Q=prefix(F,p);sign,t=terminal(Q,m,cap)
  if sign is None:return False,Q
  assert sign
 assert raw.verify(F,raw.mark(tuple(p)))
 return True,tuple(p)
tries=0;timeouts=0
for m in range(1,5):
 for v in itertools.product((0,1),repeat=m):
  F=raw.encode([((i,b),) for i,b in enumerate(v)])
  for B in (0,1,m,2**m//2,2**m,2**m+5):
   cap=min(B,2**m)
   good,w=trial(F,m,cap);tries+=1
   if not good:
    _,τ=terminal(w,m,2**m)
    assert τ>B and τ<=2**m
    timeouts+=1
   else:assert raw.verify(F,raw.mark(w))
bounds=0
for j in range(1,6):
 for c in range(1,9):
  q=j+2
  for n in range(16,45):
   # n^q > n^j ceil(log2(n^c+2)) suffices for 2^{n^q} > (n^c+2)^{n^j}.
   assert n**q>n**j*((n**c+2).bit_length())
   bounds+=1
print("actual raw audited prefix trials",tries,"clipped timeout",timeouts,"degree-exclusion bounds",bounds)
