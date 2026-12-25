import itertools,random,math
def coeff(xs):
 e=[1]
 for x in xs:
  y=e+[0]
  for j in range(1,len(y)):y[j]+=x*e[j-1]
  e=y
 return tuple(e)
def fp(xs,r):
 m=len(xs);b=m*(r+1)+2;B=1<<b
 assert all(0<=x<1<<r for x in xs)
 p=math.prod(B-x for x in xs)
 e=coeff(xs);assert all(0<=z<B for z in e)
 assert p==sum((-1)**j*z*B**(m-j) for j,z in enumerate(e))
 assert p.bit_length()<=m*b+1
 return p,e
msets=0;collisions=0
for r in range(1,5):
 for m in range(1,5):
  seen={}
  for xs in itertools.combinations_with_replacement(range(1<<r),m):
   p,e=fp(xs,r)
   assert p not in seen or seen[p]==xs
   seen[p]=xs;msets+=1
assert math.prod(6-x for x in (0,4))==math.prod(6-x for x in (2,3))==12
R=random.Random(514)
def enc(rec,field):
 # fixed number and width of fields, complete ID embedded
 z=0
 for x in rec:z=(z<<field)|x
 return z
def allpair(rows):
 return all(a[0]!=b[0] or a[1]==b[1] for a,b in itertools.combinations(rows,2))
def adj(rows):
 return all(a[0]!=b[0] or a[1]==b[1] for a,b in zip(rows,rows[1:]))
def key(rec):return rec[0],rec[2]
def cert(A,Y,w):
 if any(key(a)>=key(b) for a,b in zip(Y,Y[1:])):return False
 r=3*w
 return fp([enc(a,w) for a in A],r)[0]==fp([enc(y,w) for y in Y],r)[0] and adj(Y)
cases=checks=good=0
for t in range(300):
 m=R.randrange(1,8);w=3;A=[(R.randrange(4),R.randrange(4),i) for i in range(m)]
 Y=sorted(A,key=key)
 assert cert(A,Y,w)==allpair(A)
 good+=allpair(A);cases+=1
 for q in range(8):
  bad=list(Y);i=R.randrange(m);a,b,c=bad[i];f=R.randrange(3)
  row=[a,b,c];row[f]^=1;bad[i]=tuple(row);bad.sort(key=key)
  assert not cert(A,bad,w);checks+=1
 # Stable tie-breaker must forbid permuted equal-key distinct ID records in other order.
 for i in range(m-1):
  if Y[i][0]==Y[i+1][0]:
   bad=list(Y);bad[i],bad[i+1]=bad[i+1],bad[i];assert not cert(A,bad,w)
   checks+=1;break
print('PI207 exact product controls',msets,'multisets',cases,'record cases',good,'passing congruence',checks,'wrong-record/order rejections; too-small base counterexample')
