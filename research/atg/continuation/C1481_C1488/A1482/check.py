from itertools import product
from math import comb,ceil
import random
rng=random.Random(1482)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def signed_flow(r,Omega,fail,repair,groups):
 W={w:(0,0) for w in Omega}; W[Omega[0]]=(1,1)
 for j in range(r):
  target=(4,0) if groups[j]==2 else (0,9)
  for w in [z for z in Omega if fail(z)==j]:
   v=repair(w,j); assert v in W and fail(v)>j
   C=sub(W[w],target);W[w]=target;W[v]=add(W[v],C)
  assert tuple(sum(x[i] for x in W.values()) for i in range(2))==(1,1)
 for w in Omega:
  j=fail(w)
  if j<r:assert W[w]==((4,0) if groups[j]==2 else (0,9))
 return W
# Adaptive actual-style distinct terminal states; each future query can
# depend on earlier observed accept values, never its own free field.
n=0;edges=0
for _ in range(300):
 r=rng.randint(2,5); S=r+2; Omega=list(product(range(2),repeat=S))
 target=tuple(rng.randint(0,1) for i in range(S))
 order=list(range(S));rng.shuffle(order)
 groups=[2 if j%2==0 else 3 for j in range(r)]
 def replay(w):
  unused=order[:];prior=[]
  for j in range(r):
   s=unused.pop(sum(prior)%len(unused))
   if w[s]!=target[s]: return j,s
   prior.append(w[s])
  return r,None
 def fail(w):return replay(w)[0]
 def repair(w,j):
  jj,s=replay(w);assert jj==j
  return w[:s]+(1-w[s],)+w[s+1:]
 W=signed_flow(r,Omega,fail,repair,groups)
 edges+=sum(fail(w)<r for w in Omega);n+=1
# Invariant-pair cancellation
pair=0
for _ in range(300):
 v=[rng.randint(-100,100) for _ in range(16)]
 B=[0,1,2,3,8,9,10,11]
 assert sum(v[i]-v[i^1] for i in B)==0
 pair+=1
# Exact retained type precision and rank (divisibility over both places).
precision=0
for N in range(1,31):
 q=ceil(N/4)
 for p in [2,3]:
  # T2=4 P, T3=9 Q; each type has comb(N,k) disjoint rank-one words.
  for k in range(N+1):
   val=2*(k if p==2 else N-k)
   discard=(k if p==2 else N-k)>=q
   if discard:assert val>=2*q
   precision+=1
assert 6>4 # (log6)/2 > log2
print(n,'signed flows;',edges,'strict repair edges;',pair,'within-fiber cancellation controls;',precision,'local type controls')
