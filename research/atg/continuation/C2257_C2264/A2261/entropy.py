from itertools import product
from collections import Counter
from fractions import Fraction as Q
import math,random
def H(C):
 N=sum(C.values());return -sum(v/N*math.log2(v/N) for v in C.values() if v)
rng=random.Random(2261);tests=0
for K,m in ((2,2),(2,3),(4,2)):
 pools=list(product((0,1),repeat=K*m));N=len(pools)
 masks=[lambda r: True, lambda r:r[0]==0, lambda r:sum(r)%2==1,lambda r:r[:2]==(0,0)]
 for B in masks:
  active=[r for r in pools if B(r)];alpha=Q(len(active),N)
  for mode in range(3):
   C=Counter();ZC=Counter();good=Counter();den=len(active)*K*m
   for r in active:
    k0=(sum(r) if mode==0 else (r[0]+2*r[-1] if mode==1 else r[0]))%K
    for k in range(K):
     z=r[k*m] if k==k0 else 0;ZC[k,z]+=1
     for j in range(m):
      key=(k,z,j,r[k*m+j]);C[key]+=1
      if k==k0:good[key]+=1
   assert Q(sum(good.values()),den)==Q(1,K)
   tv=sum(abs(Q(C[k,z,j,x],den)-Q(v,2*den)) for (k,z),v in ZC.items() for j in range(m) for x in (0,1))/2
   kl=1+H(ZC)+math.log2(m)-H(C)
   bound=(1+math.log2(1/float(alpha)))/m
   assert kl<=bound+1e-10 and float(tv)<=math.sqrt(bound*math.log(2)/2)+1e-10
   win=sum(Q(v,2*den) for (k,z),v in ZC.items() for j in range(m) for x in (0,1) if good[k,z,j,x])
   assert win>=Q(1,K)-tv
   tests+=1
print('conditional bank activity entropy and verified-key transfer',tests)
