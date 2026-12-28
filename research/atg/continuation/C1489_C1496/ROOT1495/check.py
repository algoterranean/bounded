from itertools import product
from collections import Counter
from math import log
# E1470 two distinct pairs have actual independent canonical witness slice.
O=list(product((0,1),repeat=2))
assert Counter(a for a,b in O)==Counter(b for a,b in O)
assert Counter(a==a for a,b in O)!=Counter(a==b for a,b in O)
assert Counter(a*a for a,b in O)!=Counter(a*b for a,b in O)
# coordinate ideals and annihilator optimum over Z/p^h
def val(a,p,h):
 a%=p**h
 if a==0:return h
 j=0
 while a%p==0:a//=p;j+=1
 return j
checks=0
for p,h,r in ((2,1,3),(2,2,3),(2,3,2),(3,1,3),(3,2,2),(5,1,2)):
 q=p**h
 for w in product(range(q),repeat=r):
  b=[h-val(x,p,h) for x in w]
  # any coordinate ideal contained in aggregate kernel must be at least
  # the annihilator exponent; exact best quotient cardinality
  opts=[]
  for e in product(range(h+1),repeat=r):
   if all((w[i]*p**e[i])%q==0 for i in range(r)):
    assert all(e[i]>=b[i] for i in range(r))
    opts.append(sum(e)); checks+=1
  assert min(opts)==sum(b)
# actual ROOT1479 signed matrix weights' sector coefficients
W=[(0,3**14),(4-2**14,9-3**14),(1,0),(2**14-1,0)]
assert tuple(sum(x[i] for x in W) for i in range(2))==(4,9)
vals={}
for p in (2,3):
 vals[p]=[min(val(a,p,100) for a in w) for w in W]
assert vals=={2:[0,2,0,0],3:[14,2,0,1]}
assert sum(20-x for x in vals[2])==78 and sum(20-x for x in vals[3])==63
print(f'{checks} finite exact coordinate-ideal/profile checks; actual marginal operation collision; signed source 78/63 prime digits at precision20.')
import sympy as s
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
import random
rng=random.Random(1495)
def rprec(A,p,h):
 S=smith_normal_form(A,domain=ZZ)
 return sum(val(int(S[i,i]),p,h)<h for i in range(min(S.rows,S.cols)))
def rbcheck(Es,p,h):
 n=Es[0].rows
 lhs=sum(rprec(e,p,h) for e in Es)
 rhs=n+sum(rprec(e-e*e,p,h) for e in Es)+sum(rprec(a*b,p,h) for i,a in enumerate(Es) for j,b in enumerate(Es) if i!=j)
 assert lhs<=rhs
 return lhs,rhs
rc=0
for n,r in ((2,2),(3,2),(2,4),(4,4)):
 for _ in range(20):
  Es=[s.Matrix(n,n,[rng.randrange(-3,4) for j in range(n*n)]) for i in range(r)]
  for p,h in ((2,1),(2,3),(3,2)):
   rbcheck(Es,p,h);rc+=1
J=s.Matrix([[0,0,-1],[1,0,-5],[0,1,0]])
# four actual indicator labels assigned distinct nonzero codebook elements
Es=[s.eye(3),J,J**2,J+s.eye(3)]
for p in (2,3):
 lhs,rhs=rbcheck(Es,p,5); assert lhs==12 and rhs>=12
print(f'{rc} random prime-power block rank controls and two full-price codebook indicator tests.')
