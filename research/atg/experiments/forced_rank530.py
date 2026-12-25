import itertools,random,math
R=random.Random(530)
def feat(t,h,b):
 p=0;j=0
 for s in range(b+1):
  for I in itertools.combinations(range(h),s):
   if all(t>>i&1 for i in I):p|=1<<j
   j+=1
 return p
def rank(xs):
 B={}
 for v in xs:
  while v:
   k=v.bit_length()-1
   if k not in B:B[k]=v;break
   v^=B[k]
 return len(B)
coeff_checks=0;cases=0
for h in range(0,5):
 for b in range(h+1):
  vs=[feat(t,h,b) for t in range(1<<h)]
  p=sum(math.comb(h,i) for i in range(b+1))
  assert rank(vs)==p
  if p<=11:coefs=range(1,1<<p)
  else:coefs=[R.randrange(1,1<<p) for _ in range(1000)]
  assert min(sum((x&v).bit_count()%2 for v in vs) for x in coefs)>=1<<(h-b)
  # A degree-b monomial attains the bound.
  j=sum(math.comb(h,i) for i in range(b))
  assert sum((v>>j)&1 for v in vs)==1<<(h-b)
  coeff_checks+=len(coefs);cases+=1
stable=checks=correlated=0
for trial in range(500):
 h=R.randrange(1,8);b=R.randrange(h+1);K=1<<h
 p=sum(math.comb(h,i) for i in range(b+1));f=R.randrange(K+1)
 E=set(R.sample(range(K),f));A=[x for x in range(K) if x not in E]
 rt=rank(feat(t,h,b) for t in A)
 assert rt>=max(0,p-f)
 if f<(1<<(h-b)):assert rt==p;stable+=1
 # For small p, enumerate actual dual supported-hole codewords and count nullity.
 if p<=10:
  null=sum(all((coef&feat(t,h,b)).bit_count()%2==0 for t in A) for coef in range(1<<p))
  assert null==1<<(p-rt)
 m=3
 joint=[(R.randrange(1<<m)<<h)|t for t in A]
 assert rank(feat(w,h+m,b) for w in joint)>=rt
 correlated+=1;checks+=1
print('PI209 Boolean weight controls',cases,'degree/dimension cases',coeff_checks,'coefficient tests;',checks,'punctures',stable,'full-rank erasure cases',correlated,'arbitrary prefix lifts')
# Native genuine alignment control from D520 separately retained; it emits actual forced bits on all16 positive words.
import forced520
