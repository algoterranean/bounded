from itertools import product
from fractions import Fraction
import sympy as s
count=0
for m in range(1,4):
 for a in product(range(4), repeat=m):
  for b in product(range(4),repeat=m):
   for B in range(1,5):
    for N in range(1,5):
     fast=all(N*x>=min(B,y) for x,y in zip(a,b))
     slow=all(sum(a[i] for i in I)>=min(B,*(b[i] for i in I)) for I in product(range(m),repeat=N))
     assert fast==slow
     count+=1
A=s.Matrix([[0,1,0,1,1],[0,0,1,1,1],[1,0,0,0,1],[1,0,0,1,0],[1,1,1,0,1]])
t=s.ones(5,1)
assert abs(A.det())==4 and A.inv()*t==s.Matrix([s.Rational(1,2),0,0,s.Rational(1,2),s.Rational(1,2)])
assert all(z%2==0 for z in A*s.Matrix([1,1,1,0,0])-t)
# Explicit integral tensor square sum-module witness: t=A u+2v, 2t=A w.
u=s.Matrix([1,1,1,0,0]); v=(t-A*u)/2; w=2*A.inv()*t
assert all(x.q==1 for x in v) and all(x.q==1 for x in w)
assert s.kronecker_product(t,t)==s.kronecker_product(A*u,t)+s.kronecker_product(v,A*w)
print(count,'exact finite valuation comparisons; 4 matrix controls')
