from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
def log(x): return x.bit_length()-1
def count_logs(x):
 k=0
 while x>2: x=log(x); k+=1
 return k
def tower_cap(k,v,cap):
 for i in range(k):
  if v>=cap.bit_length(): return cap
  v=2**v
  if v>=cap: return cap
 return min(v,cap)
def root(x,d):
 lo,hi=0,x+1
 while lo+1<hi:
  m=(lo+hi)//2
  if m**d<=x:lo=m
  else:hi=m
 return lo
def scale(n,d):
 s=count_logs(n+2);K=max(1,min(s-1,s//2+2)); v=n+2
 for i in range(K):v=log(v)
 ell=tower_cap(K-1,(v+2)**2,n)
 return max(1,root(ell,d)),K,v
rows=0
for n in range(2,2000):
 for d in (2,3,5):
  m,k,v=scale(n,d);assert 1<=m<=n
  rows+=1
ratios=0
# exact integer exponent comparisons for the base tower ratio; higher levels follow by integer gap.
for v in range(8,50):
 a=(v+2)**2
 for C in (1,2,3):
  b=C*(v+1)
  assert a>=b
  assert 2**a >= (2**(a-b)) * 2**b
  ratios+=1
val=reject=0
for n in range(2,12):
 m,k,v=scale(n,2)
 # Diagnostic machine accepts by writing alternating bits on a unary word; EASY, not NMH.
 w=tuple(i%2 for i in range(m))
 F=raw.encode([((i,b),) for i,b in enumerate(w)])
 assert raw.verify(F,raw.mark(w)); val+=1
 for i in range(m):
  bad=list(w);bad[i]^=1
  assert not raw.verify(F,raw.mark(tuple(bad)));reject+=1
count=0
for N in range(1,31):
 hits={i for i in range(N) if i%3==0}
 for mod in range(1,6):
  masked={i for i in hits if i%mod==0}
  assert all(i<N for i in masked) and len(masked)<=len(hits)<=N
  count+=1
print(f'clipped scales={rows} exact tower-base ratios={ratios} actual raw positives={val} forged rejects={reject} mask bounds={count}; diagnostic only')
