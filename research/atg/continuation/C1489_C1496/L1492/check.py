from random import Random
from itertools import product
rng=Random(1492)
def jump(pred,L,R):
 assert L<R and pred(L) and not pred(R)
 n=0
 while R-L>1:
  M=(L+R)//2
  if pred(M): L=M
  else:R=M
  n+=1
 assert pred(L) and not pred(L+1)
 return L,n
jchecks=0;clockchecks=0;samplechecks=0;rankchecks=0
for n in range(2,13):
 for tail in product((False,True),repeat=n-2):
  p=(True,)+tail+(False,); j,k=jump(lambda i:p[i],0,n-1)
  assert p[j] and not p[j+1] and k<=(n-1).bit_length();jchecks+=1
for _ in range(500):
 # Long, succinct, nonmonotone predicate; no enumeration of the interval.
 h=rng.randrange(30,300); T=(1<<h)+rng.randrange(300)+1
 pred=lambda i: True if i==0 else (False if i==T else ((i*7919+17)%31)<17)
 j,k=jump(pred,0,T);assert k<=T.bit_length();jchecks+=1
 # Actual capped-clock recurrence, unique one-hot values; corrupt late row.
 b=rng.randrange(2,12); tau=rng.randrange(2,100);d=rng.randrange(2,20)
 vs=[1]
 for i in range(d):vs.append(min(tau,b*vs[-1]))
 j=rng.randrange(1,d+1); corrupt=vs[:];corrupt[j]=(vs[j]+1)%(tau+1)
 assert corrupt[j]!=vs[j]
 k,_=jump(lambda i:vs[i]==corrupt[i],0,j)
 assert vs[k]==corrupt[k] and vs[k+1]!=corrupt[k+1]
 assert corrupt[k+1]!=min(tau,b*corrupt[k]);clockchecks+=1
 # A finite sampled recurrence misses an unsampled local break; this is precisely
 # what the old jump term can expose, not an ordinary model.
 n=rng.randrange(20,100);sample=set(rng.sample(range(n),5));hidden=next(i for i in range(n) if i not in sample)
 p=lambda i:i<=hidden
 assert all(not(p(i) and not p(i+1)) for i in sample)
 assert jump(p,0,n)[0]==hidden;samplechecks+=1

def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def add(A,B):return [[x+y for x,y in zip(r,s)] for r,s in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def rid(A,p):
 A=[[x%p for x in row] for row in A];r=0
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]),None)
  if i is None:continue
  A[r],A[i]=A[i],A[r];iv=pow(A[r][j],-1,p);A[r]=[x*iv%p for x in A[r]]
  for i in range(r+1,len(A)):
   v=A[i][j];A[i]=[(x-v*y)%p for x,y in zip(A[i],A[r])]
  r+=1
  if r==len(A):break
 return r
for _ in range(300):
 n=rng.randrange(2,6);I=eye(n);Z=[[0]*n for _ in range(n)]
 rand=lambda:[[rng.randrange(-4,5) for _ in range(n)] for _ in range(n)]
 X,Y,J,E,U=[rand() for _ in range(5)];A=mul(mul(X,Y),J);phi=add(sub(I,A),mul(A,E))
 residual=[sub(I,U),sub(U,phi),sub(I,X),sub(I,Y),sub(I,J),E]
 maps=[I,I,I,X,mul(X,Y),A]
 out=Z
 for L,R in zip(maps,residual):out=add(out,mul(L,R))
 assert out==I
 for p,b in product((2,3,5,7),range(1,4)):
  q=p**b;approx=[add(R,[[q*rng.randrange(-2,3) for _ in range(n)] for _ in range(n)]) for R in residual]
  out=Z
  for L,R in zip(maps,approx):out=add(out,mul(L,R))
  assert all(x%q==0 for row in sub(out,I) for x in row)
  assert sum(rid(Y,p) for Y in approx)>=n;rankchecks+=1
print(jchecks,'binary jump controls;',clockchecks,'capped-clock contradiction controls;',samplechecks,'sampled recurrence gaps;',rankchecks,'local residual congruence/rank controls')
