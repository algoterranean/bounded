from itertools import product
import random
rng=random.Random(1521)
# Circuit gates: XOR, AND, NOT, fixed base oracle parity, point oracle
base=lambda q:sum(q)%2
old={(1,)};secret=(1,0,1);real=old|{secret}
def ev(gates,w,S):
 a=list(w)
 for op,ix in gates:
  q=tuple(a[i] for i in ix)
  if op=='xor':r=q[0]^q[1]
  elif op=='and':r=q[0]&q[1]
  elif op=='not':r=1-q[0]
  elif op=='b':r=base(q)
  else:r=int(q in S)
  a.append(r)
 return a
checks=0;diff=0;omit=0
for _ in range(2500):
 gates=[]
 for i in range(8):
  op=rng.choice(['xor','and','not','b','s']);k={'xor':2,'and':2,'not':1,'b':rng.randrange(1,4),'s':rng.choice([1,3])}[op]
  gates.append((op,tuple(rng.randrange(3+i) for _ in range(k))))
 cfs=[];acts=[]
 for w in product((0,1),repeat=3):
  a=ev(gates,w,real);b=ev(gates,w,old)
  if a[-1]:acts.append(w)
  if b[-1]:cfs.append(w)
  if a!=b:
   j=next(i for i in range(3,len(a)) if a[i]!=b[i]);op,ix=gates[j-3]
   assert op=='s' and tuple(a[i] for i in ix)==secret and a[j]==1 and b[j]==0;diff+=1
  checks+=1
 if not cfs and acts:
  for w in acts:
   a=ev(gates,w,real);b=ev(gates,w,old);assert a!=b
  omit+=1
print('actual/counterfactual circuit evaluations',checks,'first differing point controls',diff,'cf-unsat actual-sat',omit)
# Avoid queried strings on either half when fewer than half are excluded.
count=0
for n in range(2,9):
 ws=list(product((0,1),repeat=n))
 for _ in range(80):
  excluded=set(rng.sample(ws,rng.randrange(1<<(n-1))))
  assert all(any(w[0]==b and w not in excluded for w in ws) for b in (0,1));count+=1
print('two-half priority avoidance controls',count)
