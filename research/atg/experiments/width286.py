"""Finite fixed-core completion controls, not native proof."""
from itertools import product
from random import Random
rng=Random(286)
checks=0
for n in range(1,5):
 for _ in range(400):
  a=tuple(rng.randrange(2) for i in range(n));cs=[]
  for k in range(rng.randrange(1,4)):
   c=[(rng.randrange(n),rng.randrange(2),bool(rng.randrange(2))) for i in range(rng.randrange(1,4))]
   i,s,f=c[0];c[0]=(i,a[i],f);cs.append(c)
  j=rng.randrange(n);b=1-a[j]
  H=[c for c in cs if not any(f for i,s,f in c)]
  core=[v for v in product((0,1),repeat=n) if v[j]==b and all(any(v[i]==s for i,s,f in c) for c in H)]
  free=[(k,i) for k,c in enumerate(cs) for i,(_,_,f) in enumerate(c) if f]
  feasible=False
  for signs in product((0,1),repeat=len(free)):
   mask=dict(zip(free,signs));new=[[(i,mask.get((k,h),s)) for h,(i,s,f) in enumerate(c)] for k,c in enumerate(cs)]
   if any(v[j]==b and all(any(v[i]==s for i,s in c) for c in new) for v in product((0,1),repeat=n)):
    feasible=True;break
  assert feasible==bool(core)
  if core:
   v=core[0];new=[]
   for c in cs:
    d=[(i,s) for i,s,f in c]
    idx=next((i for i,(_,_,f) in enumerate(c) if f),None)
    if idx is not None: pos,_=d[idx];d[idx]=(pos,v[pos])
    new.append(d)
   assert all(any(v[i]==s for i,s in c) for c in new) and v[j]==b
  checks+=1
print('PI-178 causal width controls',checks)
