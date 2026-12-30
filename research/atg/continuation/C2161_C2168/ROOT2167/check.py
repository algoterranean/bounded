"""Exact finite functions test the guarded retraction logic, not native Q."""
from itertools import product
V=tuple(range(3))
N=0;changed=0;kept=0;badrel=0;honest=0
for k in product(V,repeat=3):
 for p in product((0,1),repeat=3):
  for rr in product((0,1),repeat=9):
   def test(x):return p[x]
   def rel(x,y):return rr[x*3+y]
   def branch(x):return not test(x) and test(k[x]) and rel(x,k[x])
   def safe(x):return k[x] if branch(x) else x
   for x in V:
    y=safe(x);assert safe(y)==y
    if y!=x:assert y==k[x] and test(y) and rel(x,y);changed+=1
    else:kept+=1
    if not test(x) and test(k[x]) and not rel(x,k[x]):assert y==x;badrel+=1
    for w in V:
     m=lambda x,w:(x+w)%3
     out=m(x,w) if branch(x) else w
     assert out==(m(x,w) if not test(x) and test(k[x]) and rel(x,k[x]) else w)
   if all((not test(x) or k[x]==x) and test(k[x]) and rel(x,k[x]) for x in V):
    assert all(safe(x)==k[x] for x in V);honest+=1
   N+=1
print('exhaustive finite retractions',N,'changed',changed,'kept',kept,'relation rejects',badrel,'honest normalizers unchanged',honest)
