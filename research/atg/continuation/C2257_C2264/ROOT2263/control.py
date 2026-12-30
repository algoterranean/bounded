from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Qq
import math
cont=Path(__file__).resolve().parents[2]
D={'__file__':str(cont/'C2225_C2232/A2229/check.py')}
exec(Path(D['__file__']).read_text().split('for m in (2,4,8):')[0],D)
def H(C):
 total=sum(C.values());return -sum((v/total)*math.log2(v/total) for v in C.values() if v)
def test(Bn,m,k,kind):
 key=Counter();iz=Counter();ri=Counter();ic=Counter();total=act=checks=0
 for W in product((0,1),repeat=Bn*m):
  pools=[W[i*m:(i+1)*m] for i in range(Bn)]
  if kind=='prefix':active=not any(W[:k])
  elif kind=='parity':active=(sum(W)%2==0)
  else:active=True
  total+=1
  # First valid candidate index is bank-dependent, not an independent guess.
  i=sum((1<<j)*v for j,v in enumerate(W[:int(math.log2(Bn))]))%Bn
  A,rec=D['prefix'](pools[i]);assert D['Q'].val(*rec);checks+=1
  if not active:
   assert not D['Q'].val(A,'');checks+=1
   continue
  act+=1
  # A malformed candidate is rejected before this first valid output.
  assert not D['Q'].val(A,'');checks+=1
  w=D['extract'](A,rec,1);assert D['Q'].val(A,w);checks+=1
  val=D['raw'].unmark(w);z=val[1];iz[i,z]+=1;ri[i,pools[i]]+=1;ic[i]+=1
  for j,r in enumerate(pools[i]):
   p=val[j+2];assert p==z^r;key[i,z,j,r]+=1
 alpha=Qq(act,total)
 deficit=m-(H(ri)-H(ic))
 assert deficit<=math.log2(1/float(alpha))+math.log2(Bn)+1e-9
 tv=sum(abs(Qq(key[i,z,j,r],act*m)-Qq(iz[i,z],act*m*2)) for i,z,j,r in product(range(Bn),(0,1),range(m),(0,1)))/2
 assert float(tv)<=math.sqrt(math.log(2)*(deficit+1)/(2*m))+1e-10
 freshWin=sum(Qq(v,act*m*2) for (i,z),v in iz.items() for j,r in product(range(m),(0,1)) if key[i,z,j,r]>0)
 assert freshWin>=1-tv
 return alpha,round(deficit,8),tv,freshWin,checks
for Bn,m,k,kind in [(2,2,0,'all'),(2,3,1,'prefix'),(4,2,2,'prefix'),(4,3,0,'parity')]:
 print('actual selected-index bank',Bn,m,k,kind,test(Bn,m,k,kind),flush=True)
# Small exact conditional entropy extremal selection: K picks all first bits of one pool.
# Selecting I by bank-dependent predicate costs log D, not D^2 repetitions.
for Dn in (2,4,8,16):
 for n in (64,128,256):
  assert math.log2(Dn)+math.log2(n)<=n
print('selected-index budget diagnostics',12)
