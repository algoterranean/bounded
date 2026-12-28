from itertools import product
c=0
for n in range(2,1025):
 m=n.bit_length()
 assert (1<<m)<=2*n
 for j in range(m):
  assert (1<<(m-1))<=n
  c+=1
print('mask bounds',c)
# exhaustive maps on 2 optional mask bits; exact monotonicity and iteration
ms=range(4); monotone=0; maps=0
for V in product(ms,repeat=4):
 if all((x&y)!=x or (V[x]&V[y])==V[x] for x in ms for y in ms):
  x=0
  for _ in range(3):
   nx=V[x]; assert (nx&x)==x
   if nx==x:break
   x=nx
  assert V[x]==x
  monotone+=1
 maps+=1
assert all((x^3)!=x for x in ms)
print('maps',maps,'monotone',monotone,'complement no fixed point',len(ms))
