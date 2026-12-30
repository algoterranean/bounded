import itertools,random
import sympy as s
O=list(itertools.product((0,1),repeat=2)); w=s.Matrix([2,-1,-1,1])
raw=s.Matrix([[1]*4,[a for a,b in O],[b for a,b in O],[1-a*b for a,b in O]])
b=s.Matrix([1,0,0,0]); assert raw*w==b
full=raw.col_join(s.Matrix([[a*b for a,b in O]])); bb=s.Matrix([1,0,0,0,0])
y=s.Matrix([[1,0,0,-1,-1]])
assert y*full==s.zeros(1,4) and (y*bb)[0]==1
blocks=s.Matrix([[a for a,b in O],[(1-a)*b for a,b in O],[(1-a)*(1-b)*(1-a*b) for a,b in O]])
assert blocks*w==s.Matrix([0,-1,2])
rng=random.Random(1503)
def congr(M,w,b,q):return all(int(x)%q==0 for x in M*w-b)
def solv(M,b,q):return any(congr(M,s.Matrix(w),b,q) for w in itertools.product(range(q),repeat=M.cols))
# efficient direct brute using ints rather than sympy in inner loop
def fastsolv(M,b,q):
 rows=M.tolist();target=list(b)
 return any(all(sum(int(a)*x for a,x in zip(row,w))%q==int(t)%q for row,t in zip(rows,target)) for w in itertools.product(range(q),repeat=M.cols))
checks=0
for q in (2,3,4,5,9):
 for _ in range(20 if q<=4 else 5):
  M=s.Matrix(2,2,[rng.randrange(-6,7) for _ in range(4)])
  b=s.Matrix([1,0]);T=s.kronecker_product(M,M);bt=s.kronecker_product(b,b)
  assert fastsolv(M,b,q)==fastsolv(T,bt,q);checks+=1
slicechecks=0
for q in (2,3,4,5,8,9,25):
 for _ in range(100):
  M=s.Matrix(2,3,[rng.randrange(-10,11) for _ in range(6)]);w=s.Matrix([rng.randrange(q) for _ in range(9)])
  lam=s.Matrix([[1,0]]);S=s.kronecker_product(s.eye(3),lam*M)
  assert M*S*w==s.kronecker_product(s.eye(2),lam)*s.kronecker_product(M,M)*w
  if congr(s.kronecker_product(M,M),w,s.Matrix([1,0,0,0]),q): assert congr(M,S*w,s.Matrix([1,0]),q)
  slicechecks+=1
M=s.Matrix([1,6]);b=s.Matrix([1,0]);y=s.Matrix([[6,-1]])
assert y*M==s.zeros(1,1) and (y*b)[0]==6
for t in (1,2,3,4):
 T=s.ones(1,1);bt=s.ones(1,1)
 for _ in range(t):T=s.kronecker_product(T,M);bt=s.kronecker_product(bt,b)
 for q in (2,3,4,5,6,9,12): assert congr(T,s.Matrix([1]),bt,q)==(6%q==0)
print(f'Raw/context signed regression; {checks} base/power exhaustive congruence comparisons; {slicechecks} arbitrary-entangled slice identities; 28 primitive cofactor cases.')
