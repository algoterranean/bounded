from itertools import product
V=tuple(range(3))
changed=kept=honest=maps=0
for k in product(V,repeat=3):
 for r in product((0,1),repeat=9):
  def p(x):return k[x]==x
  def rel(x,y):return bool(r[x*3+y])
  def ok(x):return not p(x) and p(k[x]) and rel(x,k[x])
  def s(x):return k[x] if ok(x) else x
  for x in V:
   y=s(x);assert s(y)==y
   if k[k[x]]==k[x] and rel(x,k[x]):assert y==k[x]
   if y!=x:
    assert y==k[x] and k[y]==y and rel(x,y)
    changed+=1
   else:kept+=1
   for w in V:
    out=(x+w)%3 if ok(x) else w
    assert out==((x+w)%3 if y!=x else w)
    maps+=1
  if all(p(k[x]) and rel(x,k[x]) for x in V):
   assert all(s(x)==k[x] for x in V);honest+=1
print('finite k and r configurations',27*512,'changed',changed,'kept',kept,'mapped',maps,'honest',honest)
