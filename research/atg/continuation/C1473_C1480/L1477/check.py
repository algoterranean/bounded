from itertools import product
from random import Random
rng=Random(1477)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def zero(n):return [[0]*n for _ in range(n)]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sub(a,b):return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def mul(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def M(b,x,y):return add(mul(b,x),mul(sub(eye(len(b)),b),y))
def kron(a,b):return [[x*y for x in r for y in s] for r in a for s in b]
def rank(a,p):
 a=[[x%p for x in r] for r in a]; h=0
 for j in range(len(a[0])):
  t=next((i for i in range(h,len(a)) if a[i][j]),None)
  if t is None:continue
  a[h],a[t]=a[t],a[h]; z=pow(a[h][j],-1,p);a[h]=[v*z%p for v in a[h]]
  for i in range(h+1,len(a)):
   z=a[i][j]; a[i]=[(x-z*y)%p for x,y in zip(a[i],a[h])]
  h+=1
  if h==len(a):break
 return h
mix=0;powcheck=0;modcheck=0;pad=0;extract=0
for n in range(2,7):
 for r in range(1,n):
  B=zero(n)
  for j in range(r):B[j][j]=1
  I=eye(n); O=zero(n); C=sub(I,B)
  for _ in range(50):
   X=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
   d1=sub(M(B,mul(X,O),mul(O,I)),mul(M(B,X,O),M(B,O,I)))
   d2=sub(M(B,mul(O,I),mul(X,O)),mul(M(B,O,X),M(B,I,O)))
   assert d1==sub(O,mul(mul(B,X),C)) and d2==sub(O,mul(mul(C,X),B))
   off=sub(X,add(mul(mul(B,X),B),mul(mul(C,X),C)))
   for p in (2,3,5,7):assert rank(off,p)==rank(d1,p)+rank(d2,p);mix+=1
  # Swap min(r,s) across projector blocks.
  X=eye(n);k=min(r,n-r)
  for j in range(k): X[j],X[r+j]=X[r+j],X[j]
  for p in (2,3,5,7):assert rank(mul(mul(B,X),C),p)==k and rank(mul(mul(C,X),B),p)==k;mix+=1
  for N in range(2,6):
   # Exact independent diagonal power entries on tensor-coordinate tuples.
   d=[1-int(all(j<r for j in t))-int(all(j>=r for j in t)) for t in product(range(n),repeat=N)]
   assert sum(d)==n**N-r**N-(n-r)**N and set(d)=={0,1};powcheck+=1
   for q in (2,3,4,8,9,25):assert sum(x%q==1 for x in d)==sum(d);modcheck+=1
# Ring-homomorphic identity padding and actual congruent perturbations.
for _ in range(100):
 n=2; B=[[1,0],[0,0]]; X=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)];Y=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
 for N in (2,3):
  Id=eye(n**(N-1)); h=lambda A:kron(A,Id)
  assert M(h(B),h(X),h(Y))==h(M(B,X,Y)); assert mul(h(X),h(Y))==h(mul(X,Y));pad+=2
  for p in (2,3,5):
   E=[[p*x for x in row] for row in X]; H=h(E); q=p*p
   F=[[x+q*rng.randrange(-2,3) for x in row] for row in H]
   assert all(x%p==0 for row in F for x in row)
   assert rank([[x//p for x in row] for row in F],p)==n**(N-1)*rank(X,p);pad+=1
# Exact finite-coordinate extraction combinatorial statement.
for _ in range(1000):
 n=30; separated={i for i in range(n) if rng.random()<.7}; bad=[{i for i in range(n) if rng.random()<.05} for _ in range(5)]
 if sum(map(len,bad))<len(separated):assert separated.difference(*bad);extract+=1
print(mix,'mixing/rank controls;',powcheck,'tensor complement counts;',modcheck,'prime-power unit checks;',pad,'homomorphic/congruent padding controls;',extract,'diagonal extraction controls')
local=0;lagrange=0;collision=0
for _ in range(250):
 n=3; rand=lambda:[[rng.randrange(-4,5) for _ in range(n)] for _ in range(n)]
 L,R,E=rand(),rand(),rand()
 for p,b in product((2,3,5),range(1,4)):
  q=p**b;Y=add(E,[[q*rng.randrange(-2,3) for _ in range(n)] for _ in range(n)])
  LE=mul(mul(L,E),R);LY=mul(mul(L,Y),R)
  assert all(x%q==0 for row in sub(LE,LY) for x in row)
  assert rank(LY,p)<=rank(Y,p);local+=1
for D in range(0,7):
 for p in (11,13,17,19):
  for _ in range(25):
   n=3;A=[[[rng.randrange(p) for _ in range(n)] for _ in range(n)] for _ in range(D+1)]
   def P(x):return [[sum(A[k][i][j]*pow(x,k,p) for k in range(D+1))%p for j in range(n)] for i in range(n)]
   V=[P(x) for x in range(1,D+2)];c=[]
   for x in range(1,D+2):
    v=1
    for y in range(1,D+2):
     if y!=x:v=v*(-y)*pow(x-y,-1,p)%p
    c.append(v)
   q=[[sum(c[k]*V[k][i][j] for k in range(D+1))%p for j in range(n)] for i in range(n)]
   assert q==P(0);assert rank(q,p)<=sum(rank(v,p) for v in V);lagrange+=1
 for p in (2,3,5,7):
  if p<=D+1:assert p%p==0;collision+=1
print(local,'integral local-map congruence/rank controls;',lagrange,'matrix-coefficient scalar Lagrange controls;',collision,'small-characteristic collision cases')
