import sympy as s
from itertools import product,combinations
import random
# companion of x^3+5x+1 in basis 1,x,x²
J=s.Matrix([[0,0,-1],[1,0,-5],[0,1,0]])
I=s.eye(3)
labels=[sum((bit*(J**j) for j,bit in enumerate(bits)),s.zeros(3)) for bits in product((0,1),repeat=3)]
assert all((x**3+5*x+1)%p for p in (2,3) for x in range(p))
for A,B in combinations(labels,2):
 D=A-B
 assert all(int(D.det())%p for p in (2,3))
 for q in D.inv():
  assert all(int(q.q)%p for p in (2,3))
rng=random.Random(1479)
for _ in range(100):
 A=s.Matrix(3,3,[rng.randrange(-2,3) for _ in range(9)])
 B=s.Matrix(3,3,[rng.randrange(-2,3) for _ in range(9)])
 # include singular cases
 if _%2==0:A[:,2]=A[:,1]
 if _%3==0:B[:,2]=B[:,0]
 Ap,Bp=A.pinv(),B.pinv()
 P,Q=A*Ap,B*Bp
 D=A-B
 assert P-Q==(I-Q)*D*Ap+Bp.T*D.T*(I-P)
 assert (P-Q).rank()<=2*D.rank()
print('28 non-scalar codebook pairs checked at both primes; 100 rational projector local residual identities.')
