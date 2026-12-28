"""Independent finite algebra controls, not native simulator or formal proof."""
from itertools import product
from math import log, sqrt, prod
import random
R=random.Random(1434)
# Literal checker factor: physical record class and field validity are independent
# of challenge, one actual terminal sign only. Boolean controls for all choices.
count=0
for verdict in ['YES','NO','timeout']:
  for flags in product((0,1),repeat=9):
    valid_w=flags[:3]; physical=flags[3:6]; field=flags[6:9]
    def q(w,z):
      if verdict=='timeout' or not physical[z] or not field[z]:return 0
      if verdict=='YES':return 1
      return 1-valid_w[w]
    C=[[q(w,z) for z in range(3)] for w in range(3)]
    a=[1]*3 if verdict=='YES' else [1-x for x in valid_w]
    b=[p*f*int(verdict!='timeout') for p,f in zip(physical,field)]
    assert C==[[x*y for y in b] for x in a]
    for i,j,k,l in product(range(3),repeat=4):assert C[i][k]*C[j][l]==C[i][l]*C[j][k]
    count+=1
primes=(2,3,5,7,11)
def val(m,p):
  n=0
  while m%p==0:m//=p;n+=1
  return n
def deficit(ms,p,W,l):return -W*log(sum(p**(-l*val(x,p)/W) for x in ms)/len(ms))
NVAL=0; POW=0
for _ in range(500):
    ms=[prod(p**R.randrange(5) for p in primes) for j in range(R.randrange(1,6))]
    W=R.uniform(.5,5); l=R.uniform(.1,2)
    ds=[deficit(ms,p,W,l) for p in primes]
    low=[]
    for d,p in zip(ds,primes):
      q=R.randrange(6); f=sum(val(x,p)>=q for x in ms)/len(ms)
      ell=-W*log(1-f+f*p**(-l*q/W)); low.append(ell)
      assert ell<=d+1e-9
      assert d<=l*log(p)*sum(val(x,p) for x in ms)/len(ms)+1e-9
      NVAL+=1
    assert sum(low)<=sum(ds)+1e-9
    assert sum(ds)<=l*sum(log(x) for x in ms)/len(ms)+1e-9
    assert l*sum(log(x) for x in ms)/len(ms)<=l*log(max(ms))+1e-9
    assert l*log(max(ms))<=l*log(sqrt(sum(x*x for x in ms)))+1e-9
    N=R.randrange(1,4); pw=[prod(xs) for xs in product(ms,repeat=N)]
    for p,d in zip(primes,ds):
      assert abs(deficit(pw,p,W,l)-N*d)<1e-8
      POW+=1
print(f'Boolean actual-sign checker abstraction controls={count}; precision/Jensen controls={NVAL}; exact-product numerical controls={POW}')
