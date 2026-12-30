"""Independent small-ring exhaustive scalar filter minimality controls."""
from itertools import product
from math import prod
tests=0
for p,smax in ((2,4),(3,3),(5,2)):
 for s in range(1,smax+1):
  M=p**s;k=0
  while k*(k+1)//2<s:k+=1
  # Search all degree <=k-1 coefficient tuples, with P(1)=1, must not
  # vanish on nodes p,...,p^k; hence cannot be exact filter.
  for c in product(range(M),repeat=k):
   if sum(c)%M!=1:continue
   assert any(sum(a*pow(p**i,j,M) for j,a in enumerate(c))%M!=0 for i in range(1,k+1))
   tests+=1
print('all lower-degree normalized polynomials checked',tests)
checks=0
for p in (2,3,5,7):
 for s in range(1,101):
  k=0
  while k*(k+1)//2<s:k+=1
  M=p**s
  D=prod(pow(1-p**a,-1,M) for a in range(1,k+1))%M
  for h in range(0,k+4):
   val=prod((pow(p,h,M)-pow(p,a,M))%M for a in range(1,k+1))*D%M
   assert val==(h==0);checks+=1
  for i in range(1,k+1):
   v=sum(min(i,a) for a in range(1,k+1) if a!=i)
   assert v<s
print('independent exact modular filter and denominator valuation checks',checks)
