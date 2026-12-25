import itertools,random,math
R=random.Random(498)
def canon(c):
 d={};r=[]
 for i in c:
  if i not in d:d[i]=len(d)
  r.append(d[i])
 return tuple(r)
def parts(n):
 if n==0:yield ();return
 for c in parts(n-1):
  for i in range(max(c,default=-1)+2):yield c+(i,)
def canonical(c):
 if c[0]!=0:return False
 p=0
 for x in c[1:]:
  if x>p+1:return False
  p=max(p,x)
 return True
def records(c,b,F,A):
 return [[(tuple(c[i] for i in arg),c[out]) for arg,out in group] for group in F]+[[(tuple(c[i] for i in arg),b[j]) for arg,j in group] for group in A]
def sortedcheck(G):
 S=sorted(G,key=lambda x:x[0])
 return all(k!=l or a==b for (k,a),(l,b) in zip(S,S[1:]))
def paircheck(G):
 return all(k!=l or a==b for (k,a),(l,b) in itertools.combinations(G,2))
def lit(c,b,z):
 typ,a,d=z
 return c[a]==c[d] if typ=='e' else bool(b[a])
def ok(c,b,F,A,clauses,mode):
 GS=records(c,b,F,A)
 if not all((sortedcheck if mode else paircheck)(G) for G in GS):return False
 return all(any(lit(c,b,z)==s for z,s in clause) for clause in clauses)
def encode_from_E(E):
 n=len(E);r=[next(j for j in range(i+1) if E[i][j]) for i in range(n)]
 b=[not any(E[j][h] for h in range(j)) for j in range(n)]
 return tuple(sum(b[:r[i]]) for i in range(n))
fall=lambda K,k:math.prod(range(K-k+1,K+1))
cases=checks=positive=total=0
for t in range(120):
 n=R.randrange(2,6);a=R.randrange(1,4);K=n
 F=[[(tuple(R.randrange(n) for _ in range(ar)),R.randrange(n)) for _ in range(R.randrange(1,5))] for ar in (1,2)]
 A=[[(tuple(R.randrange(n) for _ in range(ar)),j) for j in range(a)] for ar in (1,)]
 atoms=[('e',i,j) for i,j in itertools.combinations(range(n),2)]+[('b',i,None) for i in range(a)]
 clauses=[[(R.choice(atoms),bool(R.randrange(2))) for _ in range(R.randrange(1,4))] for _ in range(R.randrange(5))]
 spectrum=[0]*(n+1);can_count=[0]*(n+1);col_count=0
 for c in parts(n):
  assert canonical(c)
  E=[[c[i]==c[j] for j in range(n)] for i in range(n)]
  assert encode_from_E(E)==c
  for b in itertools.product((0,1),repeat=a):
   s=ok(c,b,F,A,clauses,False);q=ok(c,b,F,A,clauses,True);assert s==q
   if s:spectrum[max(c)+1]+=1
 for c in itertools.product(range(K),repeat=n):
  assert canonical(c)==(canon(c)==c)
  for b in itertools.product((0,1),repeat=a):
   q=ok(c,b,F,A,clauses,True)
   if q:
    col_count+=1
    if canonical(c):can_count[max(c)+1]+=1
   checks+=1
 assert can_count==spectrum and col_count==sum(z*fall(K,k) for k,z in enumerate(spectrum))
 cases+=1;positive+=sum(spectrum)>0;total+=sum(spectrum)
assert canonical((0,1)) and not canonical((0,2))
print('PI205 canonical quotient controls',cases,'positive',positive,'labeled checks',checks,'total quotient models',total,'numeric-order caveat passed')
