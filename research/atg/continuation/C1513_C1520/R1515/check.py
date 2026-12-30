from itertools import product
# finite analogues: standard phases 0..k-1, other phases not represented
checks=0
for m in range(1,8):
 for seq in product(range(3),repeat=m): # 0 no success,1 witness,2 guard
  for k in range(m+1):
   # positive/relative-negative exclusivity demanded on standard part
   if 1 in seq[:k] and 2 in seq[:k]:continue
   first=next((i for i,a in enumerate(seq) if a),m)
   record=first<k
   assert record==(1 in seq[:k] or 2 in seq[:k])
   if record:assert seq[first] in (1,2)
   checks+=1
print('phase/exclusivity controls',checks)
# elapsed lower floor and finite polynomial bound
checks=0
for n in range(2,30):
 for i in range(1,10):
  elapsed=sum((n+2)**j for j in range(1,i+1))
  assert (n+2)**i<=elapsed<=(n+2)**(i+1)
  checks+=1
print('padding floor controls',checks)
# Effective finite truth tests eventually eliminate each fixed false guard.
checks=0
for bad in range(1,50):
 for nlog in range(0,50):
  ok=all(x!=bad for x in range(nlog+1))
  assert ok==(nlog<bad)
  checks+=1
print('finite guard stabilization controls',checks)
