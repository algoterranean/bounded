"""Finite component controls for PI-171, not a proof of independence."""
from random import Random
from fractions import Fraction
rng=Random(247)
checks=0
for m in range(1,6):
 for _ in range(240):
  support=[rng.randrange(3)==0 for i in range(1<<m)]
  B=1
  r=(4*B*B).bit_length()
  l=m+r
  p=[int(x) for x in support for _ in range(1<<r)]
  v=[Fraction(x) for x in p]
  # Inject at most four changes of magnitude 1/2: total squared error ≤1.
  for j in rng.sample(range(len(v)),rng.randrange(5)):
   v[j]+=rng.choice([Fraction(-1,2),Fraction(1,2)])
  assert sum((a-b)**2 for a,b in zip(p,v))<=B*B
  stack=[(0,len(v))]; visited=0; found=False
  while stack:
   a,b=stack.pop(); visited+=1
   if sum(x*x for x in v[a:b])<Fraction(1,4): continue
   if b-a==1:
    if p[a]: found=True; break
   else:
    mid=(a+b)//2;stack.extend([(mid,b),(a,mid)])
  assert found==any(support)
  assert visited<=2*(l+1)*(4*B*B+1)+1
  checks+=1
print('PI-171 finite prefix search',checks)
