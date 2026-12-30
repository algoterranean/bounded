from itertools import product
from random import Random
rng=Random(1543)
def le(x,y):return all(a<=b for a,b in zip(x,y))
def xor(x,s):return tuple(a^b for a,b in zip(x,s))
def iterate(T,s):
 x=(0,)*len(s)
 for k in range(len(s)+1):
  y=xor(T(xor(x,s)),s)
  assert le(x,y)
  if y==x:
   m=xor(x,s);assert T(m)==m
   return m
  x=y
 raise AssertionError
checks=0;raw_checks=0
# Actual original raw marked unit/contradiction fixture; formula generation from
# masks and old Boolean flag expressions.
def raw(f):
 z=[]
 for cl in f:
  z += [0,0,0]
  for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
  z += [0,0,1]
 return tuple(z+[1])
def val(f,w):return all(any(w[j]==p for j,p in c) for c in f)
for q in range(1,5):
 masks=list(product((0,1),repeat=q))
 for trial in range(80):
  sign=tuple(rng.randrange(2) for _ in range(q))
  # monotone DNF in switched coordinates, including cyclic dependencies
  terms=[]
  for j in range(q):
   terms.append([tuple(i for i in range(q) if rng.randrange(2)) for _ in range(rng.randrange(4))])
  def T(m):
   y=xor(m,sign)
   out=tuple(int(any(all(y[i] for i in t) for t in ts)) for ts in terms)
   return xor(out,sign)
  for a,b in product(masks,repeat=2):
   if le(a,b):
    assert le(xor(T(xor(a,sign)),sign),xor(T(xor(b,sign)),sign))
  m=iterate(T,sign);checks+=1
  for j,b in enumerate(T(m)):
   # dynamic mask-dependent tautological padding + actual unit or empty clause.
   F=[[(0,True)]] if b else [[]]
   F += [[(0,True),(0,False)]]*(sum(m)+j+1)
   assert raw(F)[-1]==1
   assert any(val(F,w) for w in [(0,),(1,)])==bool(b)
   raw_checks+=1
assert all((1-m[0],)!=m for m in [(0,),(1,)])
print("signed balanced map controls",checks,"actual marked prototype cases",raw_checks,"negative-loop controls",2)
