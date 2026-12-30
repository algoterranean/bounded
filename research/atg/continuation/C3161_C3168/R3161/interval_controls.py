from hidden_witness import dm,floor_degree
from random import Random
rng=Random(3161);n=0
for m in range(1,1000):
 a,b=dm(m),dm(m+1)
 assert a<b
 for d in (a,a+1,b-1,rng.randrange(a,b)):
  assert floor_degree(d)==m;n+=1
print('quasipoly every-degree interval recovery controls',n)
