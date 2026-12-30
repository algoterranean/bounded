"""Finite first-order guard/transport checks; not a native Q checker."""
from itertools import product
import random
V=(0,1); tuples=list(product(V,repeat=5)); rng=random.Random(2159)
def D(Q):
 return any(all(any((e,u,f,w,z) in Q for z in V) for f,w in product(V,repeat=2)) for e,u in product(V,repeat=2))
def Dc(Q,Can):
 return any(all(f not in Can or any((e,u,f,w,z) in Q for z in V) for f,w in product(V,repeat=2)) for e,u in product(V,repeat=2))
def fn(n):
 return {x:rng.choice(V) for x in product(V,repeat=n)}
checks=0;strict=0;yes=0
for _ in range(1200):
 K,E,A=fn(1),fn(1),fn(2);U,R=fn(2),fn(5)
 Can=set(K.values());Q={x for x in tuples if rng.randrange(4)==0}
 steps=[]
 for e,u,f,w,z in tuples:
  steps.append(((e,u,K[(f,)],A[(f,w)],z),(E[(e,)],U[(e,u)],f,w,R[(e,u,f,w,z)])))
 before=Dc(Q,Can) and not D(Q); strict+=before
 while True:
  old=len(Q)
  Q.update(y for x,y in steps if x in Q)
  if len(Q)==old:break
 assert all(x not in Q or y in Q for x,y in steps)
 assert all(x in Can for x in K.values())
 assert D(Q)==Dc(Q,Can)
 yes+=D(Q);checks+=1
# Failures when either explicit premise is dropped.
Q=set()
assert Dc(Q,set()) and not D(Q) # false canonicality of K
Q={x for x in tuples if x[2]==0}
assert Dc(Q,{0}) and not D(Q) # omitted transport
print('finite model closure checks',checks,'satisfying after closure',yes,'strict before transport',strict,'two missing-premise counterexamples')
fixed=0
for choices in product(V,repeat=2):
 K=dict(zip(V,choices))
 if all(K[K[x]]==K[x] for x in V):
  assert {K[x] for x in V}=={x for x in V if K[x]==x}
  fixed+=1
print('idempotent canonical fixed-point map controls',fixed)
