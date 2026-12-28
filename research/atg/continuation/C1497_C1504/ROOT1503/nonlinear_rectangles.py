from itertools import product, combinations
from math import gcd,log,ceil,comb
import numpy as np
e1=np.array([1,0],dtype='int64');e2=np.array([0,1],dtype='int64');zero=0*e1
p,q=2,3;t,m=2,10
alphas=[e1,e2,e1+e2]
A=[zero.copy()];B=[zero.copy()]
for i in range(6):
 A.append(-A[-1]+(2**m*alphas[i//2] if i%2==0 else zero))
 B.append(-B[-1]+(3**m*alphas[i//2] if i%2==1 else zero))
da=2**t*e1-sum(A);db=3**t*e2-sum(B)
A=[x+(-1)**i*da for i,x in enumerate(A)]
B=[x+(-1)**i*db for i,x in enumerate(B)]
v=[e1,e2,-e2];vp=[e1,e2,-e1]
W={(i,j):np.outer(A[i],v[j])+np.outer(B[i],vp[j]) for i,j in product(range(7),range(3))}
X=sum(W.values());assert (X==np.diag([4,9])).all()
def subsets(n):
 return [tuple(i for i in range(n) if (m>>i)&1) for m in range(1<<n)]
C=[]
for color in (0,1):
 rects=[]
 for rows,cols in product(subsets(3),subsets(3)):
  S={k for e in rows for k in (2*e+color,2*e+color+1)}
  R={(i,j) for i,j in product(S,cols)}
  T=sum((W[x] for x in R),np.zeros((2,2),dtype='int64'))
  p0=(2,3)[color]; expected=p0**m*np.outer(sum((alphas[e] for e in rows),zero),sum(((v if color==0 else vp)[j] for j in cols),zero))
  assert (T==expected).all()
  assert int(T[0,0])*int(T[1,1])==int(T[0,1])*int(T[1,0])
  assert (T%p0**m==0).all()
  rects.append((R,T))
 C.append(rects)
pairs=0
for (S,T),(U,V) in product(*C):
 if S&U:continue
 assert len(S|U)<21;pairs+=1
for color in (0,1):
 p0=(2,3)[color]
 for i,j in product(range(2),repeat=2):
  target=p0**m*np.outer([e1,e2][i],[e1,e2][j])
  assert any((T==target).all() for R,T in C[color])
assert gcd(2**m,3**m)==1
assert 6**(m//5)>13 and 2**(m//5)<13 and 3**(m//5)<13
h=-.2*log(.2)-.8*log(.8)
assert h<log(2)
print(f'Actual source family rule: 128 rank/content rectangle checks, {pairs} disjoint flag pairs, 8 spanning matrix units, nonlinear A1 strict rate {h:.9f} vs {log(2):.9f}; precision {2*log(6):.9f} > log13={log(13):.9f}.')
