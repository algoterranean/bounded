import itertools,random,math
R=random.Random(546)
def mul(P,Q):
 a=set()
 for p in P:
  for q in Q:
   z=p|q
   if z in a:a.remove(z)
   else:a.add(z)
 return frozenset(a)
def lead(P,h):
 return max(P,key=lambda x:(x.bit_count(),tuple((x>>j)&1 for j in range(h))))
def supports(h,d):return [x for x in range(1,1<<h) if x.bit_count()<=d]
def U(lib,b):
 v={0}
 for _ in range(b):v|={a|c for a in v for c in lib}
 return v
def rank(xs):
 B={}
 for z in xs:
  while z:
   j=z.bit_length()-1
   if j in B:z^=B[j]
   else:B[j]=z;break
 return len(B)
def coeff(P):return sum(1<<x for x in P)
def value(P,t):return sum((t&a)==a for a in P)%2
def columns(h,lib,Ps,b):
 cols=[];T=set()
 for q in range(min(b,len(Ps))+1):
  for J in itertools.combinations(range(len(Ps)),q):
   P=frozenset({0})
   for j in J:P=mul(P,Ps[j])
   if not P:continue
   a=lead(P,h)
   for u in U(lib,b-q):
    F=mul(P,{u});cols.append(F)
    if not a&u:
     assert lead(F,h)==(a|u);T.add(a|u)
 return cols,T
# Overlap example.
cols,L=columns(6,supports(6,2),[frozenset({0b111}),frozenset({0b1110})],2)
assert len(L)==61 and rank(map(coeff,cols))==61
cases=tests=stable=greater=0
for _ in range(300):
 h=R.randrange(2,8);d=R.randrange(1,min(h,3)+1);b=R.randrange(1,4)
 lib=[x for x in supports(h,d) if x.bit_count()==1 or R.randrange(3)]
 Ps=[]
 for i in range(R.randrange(1,5)):
  Ps.append(frozenset(R.sample(list(range(1<<h)),R.randrange(1,min(9,1<<h)))))
 cols,T=columns(h,lib,Ps,b)
 cr=rank(map(coeff,cols));assert cr>=len(T)
 D=max(x.bit_count() for P in cols for x in P)
 n=1<<h;f=R.randrange(n+1) if R.randrange(2) else R.randrange(1<<(h-D))
 E=set(R.sample(range(n),f));S=[t for t in range(n) if t not in E]
 er=rank(sum(value(P,t)<<i for i,t in enumerate(S)) for P in cols)
 if f<(1<<(h-D)):assert er==cr>=len(T);stable+=1
 if cr>len(T):greater+=1
 tests+=len(cols);cases+=1
print('PI211 leading support controls',cases,'cases',tests,'columns',stable,'erasure-stable',greater,'coefficient-rank-strict cases; overlap example 57+4=61')
