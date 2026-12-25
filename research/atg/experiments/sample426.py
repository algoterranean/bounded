"""Finite-field sample controls; explicit low-bit lambda, no probabilistic assumptions."""
from itertools import product
from fractions import Fraction as Fr
from random import Random
rng=Random(426)
def field_tower(target):
 q=2; mult=[[a*b for b in range(2)] for a in range(2)]
 while q<target:
  u=next(t for t in range(q) if t not in {mult[z][z]^z for z in range(q)})
  N=q*q
  def mm(a,b):
   r,s=a%q,a//q; t,v=b%q,b//q
   sv=mult[s][v]
   return (mult[r][t]^mult[u][sv]) + q*(mult[r][v]^mult[s][t]^sv)
  new=[[mm(a,b) for b in range(N)] for a in range(N)]
  assert all(new[a][0]==0 and new[a][1]==a for a in range(N))
  assert all(any(new[a][b]==1 for b in range(1,N)) for a in range(1,N))
  mult=new;q=N
 return q,mult
def rows(n,q,mul):
 out=[]
 for b in range(q):
  powers=[1]
  for _ in range(n-1):powers.append(mul[powers[-1]][b])
  for a in range(q):
   out.append(sum((mul[a][t]&1)<<j for j,t in enumerate(powers)))
 return out
checks=0; affinechecks=0; padded=0
for q0,n in [(2,2),(4,4),(5,5),(8,7),(16,8)]:
 q,mu=field_tower(q0)
 D=rows(n,q,mu)
 assert len(D)==q*q
 for c in range(1,1<<n):
  roots=0
  for b in range(q):
   v=0;p=1
   for j in range(n):
    if c>>j&1:v^=p
    p=mu[p][b]
   roots+=v==0
  bias=sum(1 if (x&c).bit_count()%2==0 else -1 for x in D)
  assert bias==q*roots and roots<=n-1
  checks+=1
 for i in range(n):
  for p in range(1<<i):
   for b in (0,1):
    matches=sum(((x&p).bit_count()%2)^b==((x>>i)&1) for x in D)
    assert abs(Fr(matches,len(D))-Fr(1,2))<=Fr(n-1,2*q);affinechecks+=1
 for _ in range(10):
  m=3*len(D)+rng.randrange(len(D))
  DD=D*(m//len(D))+[0]*(m%len(D))
  assert len(DD)==m
  c=rng.randrange(1,1<<n)
  bias=lambda L:Fr(sum((-1)**((x&c).bit_count()%2) for x in L),len(L))
  assert abs(bias(DD)-bias(D))<=Fr(2*(m%len(D)),m)
  padded+=1
print("PI196 exact finite field character controls",checks,"affine predictor checks",affinechecks,"exact sample lengths",padded)
