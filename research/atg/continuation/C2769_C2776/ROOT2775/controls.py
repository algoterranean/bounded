from fractions import Fraction as Q
from random import Random
rng=Random(2775)
# Actual truth-table acceptance and adversarial off-promise estimation noise.
# Each dense set encoded as bits; approximate estimates can deviate up to 2 eps.
checks=0
for m in range(1,11):
 for _ in range(300):
  vals=[rng.randrange(2) for _ in range(1<<m)]
  if sum(vals)*2<len(vals): vals=[1-x for x in vals]
  eps=Q(1,64*m); path=vals; initial=Q(sum(vals),len(vals)); loss=0
  for i in range(m):
   k=len(path)//2
   c0,c1=path[:k],path[k:]
   p0,p1=Q(sum(c0),k),Q(sum(c1),k)
   h0=p0+rng.randint(-2,2)*eps; h1=p1+rng.randint(-2,2)*eps
   parent=Q(sum(path),len(path))
   path=c0 if h0>=h1 else c1
   child=Q(sum(path),len(path))
   assert child>=parent-4*eps
   loss+=4*eps
   assert child>=initial-loss
   checks+=1
  assert path==[1]
print(checks,'actual truth-table density choices with adversarial error')
# grid estimate despite arbitrary answers inside promise gap
checks=0
for m in range(1,11):
 den=64*m
 for size in range(1,129):
  p=Q(rng.randrange(size+1),size);eps=Q(1,den)
  yes=[]
  for k in range(den+1):
   t=Q(k,den)
   ans=1 if p>=t+eps else 0 if p<=t-eps else rng.randrange(2)
   if ans: yes.append(t)
  est=max(yes,default=Q(0));assert abs(p-est)<=2*eps
  checks+=1
print(checks,'arbitrary off-promise answer grid estimates')
