"""Actual historical raw Val and canonical tags; exact rational and Laurent rank controls.
No arbitrary proof-source factorization is inferred from these controls."""
from pathlib import Path
import sys,itertools,random
from fractions import Fraction as Qr
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(root/'C1505_C1512/A1510'))
import closure2sat as raw
p=root/'C2153_C2160/L2158/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('def validate(F):')[0],env)
normalize=env['normalize']
rng=random.Random(2198)
def tag(G,s):
 C=raw.parse(G);assert C is not None
 q=raw.width(C);v=q+len(s)
 T=[]
 for i,b in enumerate(s):
  T.extend((((q+i,b),(v,0)),((q+i,b),(v,1))))
 T.append(((q,1-s[0]),(v,0)))
 return bytes(raw.encode(tuple(sorted(tuple(sorted(c)) for c in C+tuple(T)))))
def words(n):return list(itertools.product((0,1),repeat=n))
def rank(A):
 A=[list(map(Qr,row)) for row in A];i=0
 for j in range(len(A[0]) if A else 0):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];pivot=A[i][j]
  A[i]=[a/pivot for a in A[i]]
  for k in range(i+1,len(A)):
   if A[k][j]:
    c=A[k][j];A[k]=[b-c*a for a,b in zip(A[i],A[k])]
  i+=1
  if i==len(A):break
 return i
cases=entries=guardchecks=0;maxbits=0
for core in [(),(((0,1),),),(((0,1),(1,1)),((0,1),(1,0))),(((0,1),(2,1)),((1,1),(2,0)))]:
 G=bytes(normalize(bytes(raw.encode(core)),count=False)[0]);q=raw.width(raw.parse(G))
 a=next(x for x in words(q) if Q.val(G,raw.mark(x)))
 for m in (3,4,5):
  S=words(m);F=[tag(G,s) for s in S]
  assert len(set(F))==len(S)
  for f in F:assert bytes(normalize(f,count=False)[0])==f
  matrix=[[Qr(int(Q.val(f,raw.mark(a+t+(0,)))),2) for t in S] for f in F]
  assert all(matrix[i][j]==Qr(int(i==j),2) for i in range(len(S)) for j in range(len(S)))
  assert rank(matrix)==len(S)
  for f in F:
   assert all(not Q.val(f,raw.mark(a+t+(1,))) for t in S)
   guardchecks+=len(S)
  maxbits=max(maxbits,max(map(len,F)));entries+=len(S)**2;cases+=1
print('actual marked canonical diagonal families',cases,'Val/2 entries',entries,'guard-negative checks',guardchecks,'max marked raw bits',maxbits)
# Approximate modular identity can have smaller rank, with explicitly paid height.
# 2x2 rank-one block: [[M+1/2,M],[M+1,M+1/2-1/(4(M+1/2))]].
for N in (2,4,8,16,32):
 M=4*N
 block=[[Qr(M)+Qr(1,2),Qr(M)],[Qr(M+1),Qr(M)+Qr(1,2)-Qr(1,4)/(Qr(M)+Qr(1,2))]]
 A=[[block[i%2][j%2] if i//2==j//2 else Qr(0) for j in range(N)] for i in range(N)]
 def dist(a):return abs(a-round(a))
 assert rank(A)==N//2
 h=max(abs(z).numerator.bit_length() for row in A for z in row)
 assert all(abs(z)<=2**h for row in A for z in row)
 assert all(dist(A[i][j]-Qr(int(i==j),2))<=Qr(1,16*N) for i in range(N) for j in range(N))
 assert N<=rank(A)*(h+(N.bit_length()-1)+8)
 # Cross confusion: width q from block-color matrix, only same-color cross pairs bad.
 for colors in range(1,min(N,5)+1):
  C=[[Qr(int(i%colors==j%colors),2) for j in range(N)] for i in range(N)]
  E=sum(C[i][j]!=0 for i in range(N) for j in range(i+1,N))
  assert rank(C)==colors and N*N<=colors*(2*E+N)
print('exact rank-defective mod-one half-identity controls',5,'cross-confusion block controls',2+4+5+5+5)
# GLN group-algebra rank extraction: reduce exponents mod 2d+1, recover
# final support kept functional even though individual factors far outside box.
def add(A,B):
 C=A.copy()
 for x,v in B.items():C[x]=C.get(x,0)+v
 return {x:v for x,v in C.items() if v}
def prod(A,B,mod=None):
 C={}
 for x,v in A.items():
  for y,w in B.items():
   z=tuple(a+b for a,b in zip(x,y));z=tuple(i%mod for i in z) if mod else z
   C[z]=C.get(z,0)+v*w
 return {x:v for x,v in C.items() if v}
def red(A,M):
 C={}
 for x,v in A.items():
  z=tuple(i%M for i in x);C[z]=C.get(z,0)+v
 return {x:v for x,v in C.items() if v}
def shift(A,off):return {tuple(a+b for a,b in zip(x,off)):v for x,v in A.items()}
checks=0
for dim in (1,2):
 d=2;M=2*d+1;box=list(itertools.product(range(-d,d+1),repeat=dim));group=list(itertools.product(range(M),repeat=dim))
 residues={tuple(x%M for x in e):e for e in box};assert len(residues)==len(box)
 for trial in range(10):
  width=2;N=7
  def small():return {x:rng.randrange(-3,4) for x in itertools.product((-1,0,1),repeat=dim)}
  off=tuple(11+j for j in range(dim))
  A=[[shift(small(),off) for _ in range(width)] for _ in range(N)]
  B=[[shift(small(),tuple(-j for j in off)) for _ in range(N)] for _ in range(width)]
  weight={e:Qr(rng.randrange(-2,3),2) for e in box}
  def kept(T):return sum(weight[e]*v for e,v in T.items())
  def phi(T):return sum(weight[residues[e]]*v for e,v in T.items())
  X=[];Y=[]
  for i in range(N):
   X.append([red(A[i][r],M).get(g,0) for r in range(width) for g in group])
  for r in range(width):
   for g in group:Y.append([phi(prod({g:1},red(B[r][j],M),M)) for j in range(N)])
  out=[]
  for i in range(N):
   row=[]
   for j in range(N):
    T={}
    for r in range(width):T=add(T,prod(A[i][r],B[r][j]))
    assert all(e in weight for e in T)
    val=kept(T);assert val==sum(a*Y[z][j] for z,a in enumerate(X[i]))
    row.append(val);checks+=1
   out.append(row)
  assert rank(out)<=width*M**dim
print('exact final-support Laurent extraction controls',checks,'factor exponents outside box, dimensions 1,2')
