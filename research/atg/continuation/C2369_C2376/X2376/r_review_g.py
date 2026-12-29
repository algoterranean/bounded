from itertools import product,permutations
from fractions import Fraction as F
from random import Random
rng=Random(2376)
# Exhaustive sentinel-valued source on three bits, random colors across four,
# test conditional overwrite coupling, actual count and weighted influences.
def pts(m):return list(product((0,1),repeat=m))
checks=0
for m in (2,3,4,5):
 dom=pts(m)
 for _ in range(100):
  tab={a:rng.randrange(4)-1 for a in dom}
  def flip(a,j):return tuple((1-b if i==j else b) for i,b in enumerate(a))
  inf=[F(sum(tab[a]!=tab[flip(a,j)] for a in dom),len(dom)) for j in range(m)]
  for C in range(1,min(3,m)+1):
   B=list(rng.sample(list(range(m)),C));u=rng.choice(pts(C))
   def over(a):
    out=list(a)
    for j,v in zip(B,u):out[j]=v
    return tuple(out)
   diff=F(sum(tab[a]!=tab[over(a)] for a in dom),len(dom))
   budget=sum(2**k*inf[j] for k,j in enumerate(B))
   assert diff<=budget
   for y in (0,1,2):
    old=F(sum(t==y for t in tab.values()),len(dom))
    new=F(sum(tab[over(a)]==y for a in dom),len(dom))
    assert old-new<=diff
    joint=F(sum(tab[a]==y and all(a[j]==v for j,v in zip(B,u)) for a in dom),len(dom))
    assert joint==new/2**C
    checks+=1
print('independent sentinel overwrite influence',checks)
# random coherent p^v coefficient filters, arbitrary other coefficients, max
# monomial support d; validate restricted density on every actual label.
coherent=0
for p in (2,3,5):
 for C,m in ((1,2),(2,3),(3,4)):
  Z=pts(m)
  for _ in range(40):
   s=3;mod=p**s;v=rng.randrange(s);unit=rng.randrange(1,p)
   I=rng.randrange(1<<m);d=I.bit_count()
   supports=[j for j in range(1<<m) if j.bit_count()<=d]
   for u in pts(C):
    coeff={i:rng.randrange(mod) for i in supports}
    coeff[I]=(p**v*unit+p**(v+1)*rng.randrange(mod))%mod
    assert coeff[I]%(p**(v+1))==p**v*unit
    vals=[]
    for z in Z:
     vals.append(sum(c for i,c in coeff.items() if all((not i>>j&1) or z[j] for j in range(m)))%mod)
    count=sum(x!=0 for x in vals)
    assert count>=2**(m-d)
    # Möbius inverse retrieves chosen coefficient exactly, including nonunit.
    rec=sum((-1)**(I.bit_count()-j.bit_count())*vals[Z.index(tuple((j>>k)&1 for k in range(m)))] for j in range(1<<m) if j&I==j)%mod
    assert rec==coeff[I]
    coherent+=1
print('independent valuation coefficient recurrence and density',coherent)
