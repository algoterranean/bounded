from itertools import product
from collections import Counter
from fractions import Fraction
import math,random
def H(C):
 n=sum(C.values())
 return -sum((v/n)*math.log2(v/n) for v in C.values() if v)
rng=random.Random(2253);tests=0;maxratio=0
for d,m in ((2,2),(2,3),(3,2),(2,4)):
 pools=list(product((0,1),repeat=d*m));J=list(product(range(m),repeat=d));N=len(pools)
 maps=[[r[0] for r in pools],[sum(r)%2 for r in pools],[int(sum(r)*2>=d*m) for r in pools]]
 maps += [[rng.randrange(4) for r in pools] for _ in range(30)]
 for Z in maps:
  zc=Counter(Z);hz=H(zc);counts=Counter()
  for r,z in zip(pools,Z):
   for j in J:counts[z,j,tuple(r[k*m+j[k]] for k in range(d))]+=1
  uniform=1<<d;den=N*len(J)
  tv=sum(abs(Fraction(counts[z,j,x],den)-Fraction(v,den*uniform)) for z,v in zc.items() for j in J for x in product((0,1),repeat=d))/2
  I=hz+d+math.log2(len(J))-H(counts)
  assert I<=hz/m+1e-10 and float(tv)<=math.sqrt(hz*math.log(2)/(2*m))+1e-10
  if hz>0:maxratio=max(maxratio,I/(hz/m))
  tests+=1
print('Cartesian-pool entropy checks',tests,'max I/(H(Z)/m)',round(maxratio,10))
