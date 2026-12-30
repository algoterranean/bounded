from itertools import product
import random
R=random.Random(1476)

def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def zero(n):return [[0]*n for _ in range(n)]
def mod(x,p):return x%p if p else x
def add(A,B,p=0):return [[mod(x+y,p) for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B,p=0):return [[mod(x-y,p) for x,y in zip(a,b)] for a,b in zip(A,B)]
def mul(A,B,p=0):return [[mod(sum(x*y for x,y in zip(a,col)),p) for col in zip(*B)] for a in A]
def cols(vs):return list(map(list,zip(*vs)))
def kron(A,B,p=0):return [[mod(A[i][j]*B[k][l],p) for j in range(len(A[0])) for l in range(len(B[0]))] for i in range(len(A)) for k in range(len(B))]
def power(A,N,p=0):
 C=[[1]]
 for _ in range(N):C=kron(C,A,p)
 return C

def rr(A,p,ncols=None):
 B=[[x%p for x in a] for a in A];ncols=len(B[0]) if ncols is None and B else ncols or 0
 piv=[];r=0
 for c in range(ncols):
  q=next((q for q in range(r,len(B)) if B[q][c]),None)
  if q is None:continue
  B[r],B[q]=B[q],B[r];v=pow(B[r][c],-1,p);B[r]=[x*v%p for x in B[r]]
  for q in range(len(B)):
   if q!=r and B[q][c]:
    v=B[q][c];B[q]=[(x-v*y)%p for x,y in zip(B[q],B[r])]
  piv.append(c);r+=1
 return B,piv

def rank(A,p):return len(rr(A,p)[1])
def inv(A,p):
 n=len(A);out,ps=rr([a+b for a,b in zip(A,eye(n))],p,n)
 assert len(ps)==n
 return [r[n:] for r in out]
def null(A,p):
 n=len(A[0]);B,piv=rr(A,p);ans=[]
 for f in range(n):
  if f in piv:continue
  v=[0]*n;v[f]=1
  for row,j in zip(B,piv):v[j]=-row[f]%p
  ans.append(v)
 return ans

def repair(B,p):
 n=len(B);ks=null(sub(mul(B,B,p),B,p),p);basis=ks[:]
 for v in eye(n):
  if rank(cols(basis+[v]),p)>len(basis):basis.append(v)
 H=cols(basis);Hinv=inv(H,p)
 imgs=[[sum(x*y for x,y in zip(row,v))%p for row in B] for v in ks]+[[0]*n]*(n-len(ks))
 Q=mul(cols(imgs),Hinv,p)
 assert mul(Q,Q,p)==Q
 assert rank(sub(Q,B,p),p)<=rank(sub(mul(B,B,p),B,p),p)
 return Q

def sectors(ps,n,p):
 out=[eye(n)]
 for P in ps:out=[mul(R,x,p) for R in out for x in (P,sub(eye(n),P,p))]
 return out

def joint(bs,p):
 n=len(bs[0]);ps=[]
 for B in bs:
  Q=repair(B,p)
  blocks=[]
  for E in sectors(ps,n,p):
   piv=rr(E,p)[1]
   if piv:blocks.append([[row[j] for row in E] for j in piv])
  basis=[v for block in blocks for v in block];H=cols(basis);Hi=inv(H,p)
  T=mul(mul(Hi,Q,p),H,p);D=zero(n);a=0
  for block in blocks:
   b=a+len(block);L=repair([row[a:b] for row in T[a:b]],p)
   for i in range(a,b):
    for j in range(a,b):D[i][j]=L[i-a][j-a]
   a=b
  P=mul(mul(H,D,p),Hi,p);assert mul(P,P,p)==P
  assert all(mul(P,T,p)==mul(T,P,p) for T in ps)
  ps.append(P)
 return ps

repairs=joints=0
for p in (2,3,5,7):
 for _ in range(60):
  n=5
  while True:
   U=[[R.randrange(p) for _ in range(n)] for _ in range(n)]
   if rank(U,p)==n:break
  Ui=inv(U,p);bs=[]
  for j in range(3):
   D=zero(n)
   for i in range(n):D[i][i]=R.randrange(2)
   P=mul(mul(U,D,p),Ui,p)
   u=[R.randrange(p) for i in range(n)];v=[R.randrange(p) for i in range(n)]
   B=add(P,[[x*y for y in v] for x in u],p);bs.append(B)
   repair(B,p);repairs+=1
  out=joint(bs,p);joints+=1
  assert all(mul(x,x,p)==x for x in out)
  assert all(mul(x,y,p)==mul(y,x,p) for x in out for y in out)
  err=max([rank(sub(mul(x,x,p),x,p),p) for x in bs]+[rank(sub(mul(x,y,p),mul(y,x,p),p),p) for x in bs for y in bs])
  if err==0:assert bs==out
  assert max(rank(sub(x,y,p),p) for x,y in zip(bs,out))<=200*err

wordcount=0
for n in range(2,6):
 for r in range(1,n):
  for N in range(2,6):
   defects=sum(1 for t in product(range(n),repeat=N) if any(i<r for i in t) and any(i>=r for i in t))
   assert defects==n**N-r**N-(n-r)**N and defects>0
   wordcount+=1
U=[[1,2,-1],[0,1,3],[0,0,1]];Ui=[[1,-2,7],[0,1,-3],[0,0,1]]
assert mul(U,Ui)==eye(3)
integral=0
for r in (1,2):
 D=zero(3)
 for i in range(r):D[i][i]=1
 P=mul(mul(U,D),Ui);C=sub(eye(3),P)
 for N in (2,3):
  E=sub(sub(eye(3**N),power(P,N)),power(C,N))
  assert mul(E,E)==E
  for p in (2,3,5,7,11):
   assert rank(E,p)==3**N-r**N-(3-r)**N
   integral+=1
pert=0
for p in (2,3,5):
 for _ in range(40):
  n=2;N=3;A=[[R.randrange(p) for _ in range(n)] for _ in range(n)];B=[[R.randrange(p) for _ in range(n)] for _ in range(n)]
  assert rank(sub(power(A,N,p),power(B,N,p),p),p)<=N*n**(N-1)*rank(sub(A,B,p),p)
  pert+=1
print(f'{repairs} idempotent repairs; {joints} joint commuting repairs; {wordcount} mixed-word counts; {integral} integral modular-rank controls; {pert} tensor perturbation controls')
