"""Finite affine conditional-expectation controls."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from math import comb
rng=Random(265)
def evaleq(eq,x):
 m,r=eq; return (m&x).bit_count()%2==r
def prob(es, fixed, p):
 remaining=(1<<p)-1
 # fixed dict coordinates -> bits; reduce then Gaussian eliminate.
 piv={};rank=0
 for m,r in es:
  for i,b in fixed.items():
   if m>>i&1: r^=b;m^=1<<i
  while m:
   j=m.bit_length()-1
   if j in piv: a,b=piv[j];m^=a;r^=b
   else:piv[j]=(m,r);rank+=1;break
  if not m and r:return Fraction(0)
 return Fraction(1,1<<rank)
def upper(events,fixed,p,d):
 return sum((-1)**(j+1)*prob([e for I in S for e in events[I]],fixed,p) for j in range(1,min(d,len(events))+1) for S in combinations(range(len(events)),j))
passed=0; stronger=0
for p in range(1,8):
 for trial in range(130):
  events=[]
  for i in range(rng.randrange(1,8)):
   events.append([(rng.randrange(1<<p),rng.randrange(2)) for k in range(rng.randrange(1,5))])
  for d in (1,3,5):
   expected=upper(events,{},p,d)
   vals=[]
   for x in range(1<<p):
    s=sum(all(evaleq(e,x) for e in S) for S in events)
    vals.append(0 if not s else 1+comb(s-1,d))
   assert expected==Fraction(sum(vals),len(vals))
   if expected<1:
    fixed={}
    for i in range(p):
     fixed[i]=0; b0=upper(events,fixed,p,d)
     fixed[i]=1; b1=upper(events,fixed,p,d)
     fixed[i]=int(b1<b0)
    v=sum(b<<i for i,b in fixed.items())
    assert not any(all(evaleq(e,v) for e in S) for S in events)
    if d>1 and upper(events,{},p,1)>=1:stronger+=1
   passed+=1
print('PI-173 affine controls',passed,'stronger instances',stronger)
