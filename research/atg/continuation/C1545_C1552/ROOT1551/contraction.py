from itertools import product
from random import Random
rng=Random(1551)
p=5
h=3
mod=p**h
r=2
Z=list(product((0,1),repeat=r)); B=list(product((0,1),repeat=3))
def contraction(tab,u,t):
 return sum(tab[z,b]*__import__('math').prod(t[i] for i in range(r) if z[i]) for b in B if b[:len(u)]==u for z in Z)%mod
controls=decodes=0
for trial in range(120):
 success={b:rng.randrange(2) for b in B}
 # Lower precision can have coefficients divisible by p; varied integer signs.
 tab={(z,b):success[b]*rng.randrange(-12,13)*p**(trial%h) for z in Z for b in B}
 s=[sum(tab[z,b] for b in B)%mod for z in Z]
 if not any(s):continue
 good=0
 for t in product(range(p),repeat=r):
  v=contraction(tab,(),t)
  if not v:continue
  good+=1;prefix=()
  while len(prefix)<3:
   a=contraction(tab,prefix+(0,),t);b=contraction(tab,prefix+(1,),t)
   assert (a+b)%mod==contraction(tab,prefix,t)
   prefix+= (0,) if a else (1,)
   assert contraction(tab,prefix,t)
  assert success[prefix]
  decodes+=1
 # poly min-valuation Schwartz-Zippel bound, q=5 > 2r
 assert good >= p**r-r*p**(r-1)
 controls+=1
print('nonzero signed tables',controls,'successful conditional decodes',decodes)
