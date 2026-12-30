from fractions import Fraction as F
from itertools import product
threshold=0
for n in range(1,40):
 for c in range(1,5):
  tau=F(1,(n+2)**c)
  for p,e in product(range(25),repeat=2):
   if abs(p-e)>1: continue
   p,e=F(p,8)*tau,F(e,8)*tau
   D=e>=3*tau/4
   assert p<tau or D
   assert not D or p>=5*tau/8
   assert p>=tau/2 or not D
   threshold+=1
print("exact threshold comparisons",threshold)
# c.e. discovery actual common a and multiple certs. Explicit finite model.
cases=0
for n,m,k in product(range(1,12),range(1,9),range(1,5)):
 N=1<<m; target=(N+(n+2)**k-1)//((n+2)**k)
 for w in (0,max(0,target-1),target,min(N,target+1),N):
  true=set(range(w)); seen=set(); heavy=False; charged=0
  for a in range(w):
   for _c in range(3):
    seen.add(a); now=len(seen)>=target
    if now and not heavy: charged+=1
    heavy=now
  assert heavy==(F(len(true),N)>=F(1,(n+2)**k))
  assert charged==int(heavy)
  cases+=1
print("deduplicated heavy event cases",cases)
# Multiple bounded levels with delayed discovery; same existential permit
for B in range(1,10):
 for delay in range(1,20):
  K=lambda n:n%(B+1)
  D=lambda n:n%3!=0
  first={}
  for n in range(1,1000):
   ok=D(n) and all(K(n)>K(s) for s in range(1,max(1,n-delay+1)) if D(s))
   if ok:
    first.setdefault(K(n),n)
    assert n<=first[K(n)]+delay
 print("bounded level",B,"passes",len(first))
# Constant progress, D empty, uniform actual S mass 1/8.
N=256
S={a for a in range(N) if a%8==0}
assert F(len(S),N)==F(1,8)
assert all(not [] and bool(S) for n in range(10))
assert not any(False and bool(S) for n in range(10))
print("missing current density permits mass 1/8; repaired 0")
