from itertools import product
nchecks=0
for n in range(2,13):
 for mid in product((0,1),repeat=n-2):
  a=(1,*mid,0);l=0;r=n-1
  while r-l>1:
   j=(l+r)//2
   if a[j]:l=j
   else:r=j
  assert a[l] and not a[r] and r==l+1;nchecks+=1
print('opposite-endpoint bisection controls',nchecks)
checks=0
for n in range(1,8):
 for stage in product((0,1),repeat=n):
  s=sum(stage)
  for active in product((0,1),repeat=n):
   if sum(active)>s:assert any(a and not b for a,b in zip(active,stage))
   checks+=1
print('finite support stage controls',checks)
