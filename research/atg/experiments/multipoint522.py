import itertools,math,random
RNG=random.Random(522)
def ceil_log(n):return (n-1).bit_length()
def coeff(X):
 p=[1]
 for x in X:
  q=[0]*(len(p)+1)
  for i,a in enumerate(p):q[i]-=x*a;q[i+1]+=a
  p=q
 return p
def evals(X,T):return tuple(math.prod(t-x for x in X) for t in T)
def points(r,m,s):
 if s==m:return list(range(1<<r,(1<<r)+m))
 b=max(r,(m*(r+1)+1+s-1)//s+1)
 T=list(range(1<<b,(1<<b)+s))
 assert math.prod(T)>1<<(m*(r+1)+1)
 return T
cases=checks=0
for r in range(1,5):
 for m in range(1,5):
  Xs=list(itertools.combinations_with_replacement(range(1<<r),m))
  for s in range(1,m+1):
   T=points(r,m,s);tab={}
   for X in Xs:
    V=evals(X,T)
    assert all(z>0 and z.bit_length()<=m*max(T).bit_length() for z in V)
    assert V not in tab or tab[V]==X
    tab[V]=X;checks+=1
   cases+=1
# Build random signed polynomial products with positive distinct roots. Check height lower bound.
for _ in range(500):
 T=RNG.sample(range(1,100),RNG.randrange(1,7))
 Q=[0]*RNG.randrange(4)+[RNG.choice([-8,-3,1,7])]+[RNG.randrange(-9,10) for i in range(RNG.randrange(5))]
 P=Q
 for t in T:
  A=[0]*(len(P)+1)
  for i,a in enumerate(P):A[i]-=t*a;A[i+1]+=a
  P=A
 lo=next(x for x in P if x)
 assert abs(lo)>=math.prod(T) and lo%math.prod(T)==0
 assert all(sum(a*t**i for i,a in enumerate(P))==0 for t in T)
# complete ID records with key+id ordering, verified via multi eval equality.
def encode(z):return (z[0]<<6)|(z[1]<<3)|z[2]
def sortedkey(z):return z[0],z[2]
def oracle(A,Y,s):
 if any(sortedkey(a)>=sortedkey(b) for a,b in zip(Y,Y[1:])):return False
 T=points(9,len(A),s)
 return evals(list(map(encode,A)),T)==evals(list(map(encode,Y)),T) and all(a[0]!=b[0] or a[1]==b[1] for a,b in zip(Y,Y[1:]))
reject=0
for _ in range(200):
 m=RNG.randrange(1,8);A=[(RNG.randrange(4),RNG.randrange(4),i) for i in range(m)];Y=sorted(A,key=sortedkey)
 good=all(a[0]!=b[0] or a[1]==b[1] for a,b in itertools.combinations(A,2))
 for s in range(1,m+1):
  assert oracle(A,Y,s)==good
  bad=list(Y);i=RNG.randrange(m);a,b,c=bad[i];bad[i]=(a,b^1,c);bad.sort(key=sortedkey)
  assert not oracle(A,bad,s);reject+=1
print('PI208 exact evaluation controls',cases,'palette/length/channel cases',checks,'multiset checks',500,'root-height checks',reject,'wrong-record rejections')
