import random,itertools,heapq
R=random.Random(554)
def val(I,rows):return sum(int(a&I==I)<<i for i,a in enumerate(rows))
class Basis:
 def __init__(self,rows=()):
  self.B={}
  for a in rows:self.add(a)
 def add(self,z):
  while z:
   k=z.bit_length()-1
   if k not in self.B:self.B[k]=z;return True
   z^=self.B[k]
  return False
def rank(rows):return len(Basis(rows).B)
def order(I,c):return sum(c[i] for i in range(len(c)) if I>>i&1),tuple((I>>i)&1 for i in range(len(c)))
def greedy(rows,c):
 m=len(c);B=Basis();out=[];seen={0};Q=[(order(0,c),0)]
 while Q:
  _,I=heapq.heappop(Q)
  if B.add(val(I,rows)):
   out.append(I)
   for j in range(m):
    if I>>j&1:continue
    T=I|1<<j
    if T not in seen:seen.add(T);heapq.heappush(Q,(order(T,c),T))
 return out,len(seen)
def full(rows,c):
 B=Basis();return [I for I in sorted(range(1<<len(c)),key=lambda I:order(I,c)) if B.add(val(I,rows))]
def qbasis(rows,ordered,J):
 B=Basis(J);return [I for I in ordered if B.add(val(I,rows))]
def dualcheck(cols,r):
 n=max((v.bit_length() for v in cols),default=0);k=len(cols);B=Basis();sel=[];rvec=[]
 for i in range(n):
  row=sum(((z>>i)&1)<<j for j,z in enumerate(cols))
  if B.add(row):sel.append(i);rvec.append(row)
 assert len(sel)==k
 # Gauss on transpose: solve A lambda=e_target, augmented by identity vector at right.
 mat=[sum(((rv>>j)&1)<<i for i,rv in enumerate(rvec)) for j in range(k)]
 for j in range(k):mat[j]|=1<<(k+j)
 for j in range(k):
  t=next(i for i in range(j,k) if mat[i]>>j&1)
  mat[j],mat[t]=mat[t],mat[j]
  for i in range(k):
   if i!=j and mat[i]>>j&1:mat[i]^=mat[j]
 for t in range(r,k):
  lam=sum(((mat[i]>>(k+t))&1)<<sel[i] for i in range(k))
  assert all(((lam&col).bit_count()&1)==(j==t) for j,col in enumerate(cols))
 return len(sel)
checks=nodes=spectra=duals=escapes=0
for q in range(250):
 m=R.randrange(1,8);n=R.randrange(1,25)
 rows=[R.randrange(1<<m) for _ in range(n)];c=[R.randrange(1,20) for _ in range(m)]
 out,num=greedy(rows,c);expect=full(rows,c)
 assert out==expect and len(out)==len(set(rows));nodes+=num
 for I in out:
  assert all((I^1<<j) in out for j in range(m) if I>>j&1)
 # Joint features include all real prefix singletons, plus arbitrary actual correlated observed suffix patterns.
 J=[val(0,rows)]+[val(1<<i,rows) for i in range(m)]
 J += [R.randrange(1<<n) for _ in range(R.randrange(5))]
 B=Basis();JB=[x for x in J if B.add(x)]
 Q=qbasis(rows,out,JB);Qfull=qbasis(rows,sorted(range(1<<m),key=lambda I:order(I,c)),JB)
 assert Q==Qfull
 for C in sorted(set(order(I,c)[0] for I in range(1<<m))):
  x=rank(JB+[val(I,rows) for I in range(1<<m) if order(I,c)[0]<=C])-len(JB)
  assert x==sum(order(I,c)[0]<=C for I in Q);spectra+=1
 if Q:
  assert all(val(I,rows)>0 for I in Q)
  duals+=dualcheck(JB+[val(I,rows) for I in Q],len(JB))
 escapes+=len(Q);checks+=1
print('PI212 weighted quotient controls',checks,'pattern cases',nodes,'charged queue nodes',spectra,'cost spectrum checks',escapes,'independent escapes',duals,'common dual witness rows')
