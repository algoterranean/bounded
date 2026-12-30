from itertools import combinations, product
from collections import Counter
from math import log, comb
import random
rng=random.Random(1471)
def H(xs):
    c=Counter(xs); n=len(xs)
    return -sum(v/n*log(v/n) for v in c.values())
def kl(q,b):
    if b==0: return 0 if q==0 else float('inf')
    if b==1: return 0 if q==1 else float('inf')
    return (q*log(q/b) if q else 0)+((1-q)*log((1-q)/(1-b)) if q<1 else 0)
entropy_checks=0; positive_cases=0
for M in range(3,9):
 for k in range(1,M):
  sets=[frozenset(t) for t in combinations(range(M),k)]; eps=(M-k)/M
  for _ in range(20):
   # Deterministic, arbitrary code-dependent source function with actual
   # stopping and histories. Each subset's distinct bit string is code proxy.
   qs=[[rng.randrange(-1,M) for s in sets] for i in range(3)]
   live=[True]*len(sets); ent=0; errors=0
   for row in qs:
    query=[f if live[j] else -1 for j,f in enumerate(row)]
    fail=[f>=0 and f not in sets[j] for j,f in enumerate(query)]
    q=sum(fail)/len(sets); b=sum(f>=0 for f in query)/len(sets)*eps
    assert kl(q,b)<=H(query)+1e-10
    assert q*log(1/eps)<=H(query)+log(2)+1e-10
    for j,x in enumerate(fail):
     if x: live[j]=False; errors+=1
    ent+=H(query); entropy_checks+=1
   bound=(ent+3*log(2))/log(1/eps)
   assert errors/len(sets)<=bound+1e-9
   if bound<1: assert any(live); positive_cases+=1
# explicit one-round independent query and omitted-key sharpness
for M in range(2,60):
 sets=[frozenset(range(M))-{i} for i in range(M)]
 assert sum(0 not in s for s in sets)==1
 assert abs(H(list(range(M)))-log(M))<1e-10
 assert kl(1,1/M)<=log(M)+1e-10
# valuation telescoping with arbitrary actual integer x,y, rational scalar f
from fractions import Fraction
def val(x,p):
 if not x:return 100000
 x=Fraction(x); a,b=x.numerator,x.denominator; n=0
 while a%p==0:a//=p;n+=1
 while b%p==0:b//=p;n-=1
 return n
vc=0
for p,k,b in product((2,3,5,7),range(4),range(1,6)):
 for _ in range(30):
  x=[rng.randrange(-20,21) for _ in range(3)]
  y=[a+p**b*rng.randrange(-5,6) for a in x]
  f=lambda t:Fraction(t[0]*t[1]*t[2]+2*t[0]*t[1],p**k)
  assert val(f(x)-f(y),p)>=b-k
  vc+=1
print(f'{entropy_checks} adaptive KL/count controls; {positive_cases} random entropy-certified cases; 58 sharpness controls; {vc} valuation-telescoping controls')
# Skewed full-read source: reads whole omitted-key index, then mostly sends
# constant key; rare alternative keys keep output support >1. Test joint KL.
positive_fixed=0; joint_checks=0
for M in range(16,201):
 sets=[frozenset(range(M))-{i} for i in range(M)]
 rows=[]
 for omitted in range(M):
  # Two different outputs based on full code; mostly fixed pair; stop on error.
  f=0 if omitted%7 else 2
  row=[f]
  if f==omitted: row += [-1]
  else: row += [1 if omitted%11 else 3]
  rows.append(tuple(row))
 q=sum(any(f>=0 and f not in sets[j] for f in row) for j,row in enumerate(rows))/M
 b=sum(sum(any(f>=0 and f not in s for f in row) for s in sets)/M for row in rows)/M
 assert b<=2/M+1e-10
 assert kl(q,b)<=H(rows)+1e-10
 joint_checks+=1
 if H(rows)<log(M/2): assert q<1; positive_fixed+=1
print(f'{joint_checks} joint independent-law checks; {positive_fixed} entropy-certified skewed-code finite menu cases')
