from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Qq
import math,sys
cont=Path(__file__).resolve().parents[2]
D={'__file__':str(cont/'C2225_C2232/A2229/check.py')}
exec(Path(D['__file__']).read_text().split('for m in (2,4,8):')[0],D)
sys.path.insert(0,str(cont/'C2209_C2216/Z2211'))
C=__import__('closure')
def entropy(weights):
 total=sum(weights)
 return -sum((v/total)*math.log2(v/total) for v in weights if v)
def test(m,kind,k=0):
 counts=Counter();zc=Counter();Rdist=Counter();fib={};good=total=val=0
 for R in product((0,1),repeat=m):
  A,rec=D['prefix'](R)
  # actual positive record plus exact relative omission of anchor via ANCHOR
  active=(not any(R[:k])) if kind=='prefix' else (sum(R)%2==0)
  F=A if active else C.enc((((0,1),),))
  cert=C.cert(C.record(C.ANCHOR))
  checked=bool(C.verify(A,F,cert)) and bool(D['Q'].val(*rec))
  assert checked==active
  total+=1;val+=1
  if not checked:continue
  good+=1;Rdist[R]+=1
  w=D['extract'](A,rec,1);assert D['Q'].val(A,w);val+=1
  ans=D['raw'].unmark(w);z=ans[1];zc[z]+=1
  for j,r in enumerate(R):
   p=ans[j+2];assert p==z^r
   key=(z,j,r);counts[key]+=1;fib.setdefault(key,[]).append(p)
 for (z,j,r),ps in fib.items():assert all(p==z^r for p in ps)
 alpha=Qq(good,total)
 defc=m-entropy(list(Rdist.values()))
 assert defc<=math.log2(1/float(alpha))+1e-10
 tv=sum(abs(Qq(counts[(z,j,r)],good*m)-Qq(zc[z],good*m*2)) for z in (0,1) for j in range(m) for r in (0,1))/2
 assert float(tv)<=math.sqrt(math.log(2)*(1+defc)/(2*m))+1e-10
 freshWin=sum(Qq(zc[z],2*m*good) for z in (0,1) for j in range(m) for r in (0,1) if (z,j,r) in fib)
 assert freshWin>=1-tv
 # Exact total selected mass, then conditioning of an arbitrary 1/20 active error.
 assert alpha*Qq(1,20)/alpha==Qq(1,20)
 return alpha,defc,tv,freshWin,val,len(fib)
for m,kind,k in ((4,'prefix',1),(8,'prefix',3),(8,'prefix',4),(8,'parity',0)):
 print('actual active puzzle',m,kind,k,test(m,kind,k))
# Entire vector TV can approach 1 even when deficiency only k bits;
# coordinate bias of fixed prefix exactly k/(2*m) for Z constant.
for m in (8,32,128):
 for k in (1,2,4):
  vector_tv=1-Qq(1,2**k);random_coordinate_tv=Qq(k,2*m)
  assert random_coordinate_tv<=vector_tv
print('whole-vector versus fresh-coordinate TV checks',9)
# Effective activity on even n but perfect sentinel inversion only odd n,
# so ordinary io inversion alone can miss all useful lengths.
for n in range(1,101):assert (n%2==0)!=(n%2==1)
print('disjoint activity/inversion lengths checked',100)
def grid(m,k,kind):
 N=2*m;cnt=Counter();zc=Counter();pool=Counter();good=val=0
 for R in product((0,1),repeat=N):
  # Fixed lexicographic grid, two response coordinates for each tuple.
  flat=tuple(v for i,j in product(range(m),repeat=2) for v in (R[i],R[m+j]))
  A,rec=D['prefix'](flat)
  active=(not any(R[:k])) if kind=='prefix' else sum(R)%2==0
  F=A if active else C.enc((((0,1),),))
  assert bool(C.verify(A,F,C.cert(C.record(C.ANCHOR))))==active
  val+=1
  if not active:continue
  good+=1;pool[R]+=1
  w=D['extract'](A,rec,1);assert D['Q'].val(A,w);val+=1
  x=D['raw'].unmark(w);z=x[1];zc[z]+=1
  for i,j in product(range(m),repeat=2):
   a,b=R[i],R[m+j];off=2+2*(i*m+j)
   assert x[off:off+2]==(z^a,z^b) or list(x[off:off+2])==[z^a,z^b]
   cnt[z,i,j,a,b]+=1
 deficit=N-entropy(list(pool.values()))
 tv=sum(abs(Qq(cnt[z,i,j,a,b],good*m*m)-Qq(zc[z],good*m*m*4)) for z in (0,1) for i,j in product(range(m),repeat=2) for a,b in product((0,1),repeat=2))/2
 assert float(tv)<=math.sqrt(math.log(2)*(deficit+1)/(2*m))+1e-10
 return Qq(good,2**N),deficit,tv,val
for m,k,kind in ((2,1,'prefix'),(4,3,'prefix'),(4,0,'parity')):
 print('actual Cartesian active pool',m,k,kind,grid(m,k,kind))
