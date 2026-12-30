"""Paid exact weighted dual profiles and raw-lex minimum on actual source."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1969_C1976/Z1971/check.py'
ns={'__file__':str(p),'__name__':'z1971_weight_support'}
exec(p.read_text().split('for _ in range(')[0],ns) if False else exec(p.read_text().split('def normalize(')[0],ns)
a,make,basis,repr_in,dot,sysval,cl,lin,rem,ev,restrict,null=map(ns.get,('a','make','basis','repr_in','dot','sysval','cl','lin','rem','ev','restrict','null'))
rng=random.Random(1980)
stats=dict(cases=0,positive=0,negative=0,abort=0,steps=0,rescue=0,weighted_period=0,pin_queries=0)
def profile(fs,ids,g):
 U=basis(u for i in ids for u in fs[i][0]);O=basis(u for i,(B,D) in enumerate(fs) if i not in ids for u in B)
 I=basis(lin(U,z) for z in range(1<<len(U)) if rem(O,lin(U,z))==0)
 costs={};rep={}
 for z in range(1<<len(U)):
  vals=[fs[i][1].get(restrict(U,z,fs[i][0])) for i in ids]
  if any(v is None for v in vals):continue
  alpha=restrict(U,z,I);v=sum(vals)
  if alpha not in costs or v<costs[alpha]:costs[alpha]=v;rep[alpha]=z
 H=basis(h for h in range(1<<len(I)) if all(costs.get(x)==costs.get(x^h) for x in range(1<<len(I))))
 J=basis(lin(I,u) for u in null(H,len(I)))
 E={restrict(I,z,J):v for z,v in costs.items()}
 assert all(costs.get(z)==E.get(restrict(I,z,J)) for z in range(1<<len(I)))
 return U,O,I,J,E,rep,costs
def solve(F,k=3,rescap=8,pins=None):
 pins={} if pins is None else pins
 d=make(F)
 if d is None:return False
 vs,o,K,g,C,forms=d;m=a.width(a.parse(F));loc={v:j for j,v in enumerate(vs)}
 # Pin actual raw bits first, solve affine quotient, recompute all supports.
 z=sysval([forms[loc[v]] for v in pins if v in loc],[pins[v]^o[loc[v]] for v in pins if v in loc],g)
 if z is None:return False
 off,ker=z;ker=[sum(b<<j for j,b in enumerate(x)) for x in ker]
 # sysval gives integer particular vector.
 f1=[sum(dot(f,t)<<j for j,t in enumerate(ker)) for f in forms];o1=[o[j]^dot(forms[j],off) for j in range(len(vs))]
 C=[tuple((f1[loc[v]],b^o1[loc[v]]) for v,b in c) for c in a.parse(F)]
 owners={}
 for i,c in enumerate(a.parse(F)):
  for v,b in c:owners[v]=i
 cost0=sum((1<<(m-1-v))*b for v,b in pins.items() if v not in loc)
 fs=[]
 for i,c in enumerate(C):
  U=basis(f for f,b in c)
  assert len(U)<=k
  D={}
  for alpha in range(1<<len(U)):
   if not any(dot(alpha,repr_in(U,f))==b for f,b in c):continue
   D[alpha]=sum((1<<(m-1-v))*(o1[loc[v]]^dot(alpha,repr_in(U,f1[loc[v]]))) for v,j in owners.items() if j==i)
  if not D:return False
  fs.append((U,D))
 stack=[];g=len(ker)
 while fs:
  found=None
  for i in range(len(fs)):
   p=profile(fs,(i,),g)
   if not p[4]:return False
   if len(p[3])<len(fs[i][0]) or not p[3]:found=((i,),p);break
  if found is None:
   for i,j in itertools.combinations(range(len(fs)),2):
    p=profile(fs,(i,j),g)
    if not p[4]:return False
    if len(p[3])<=k:found=((i,j),p);break
  if found is None:break
  ids,(U,O,I,J,E,rep,costs)=found
  fs=[x for i,x in enumerate(fs) if i not in ids]
  if J:fs.append((J,E))
  else:cost0+=E[0]
  stack.append((U,O,I,J,E,rep,costs))
  stats['steps']+=1;stats['weighted_period']+=len(I)-len(J);stats['rescue']+=int(len(I)>k>=len(J))
 R=basis(u for B,D in fs for u in B)
 if len(R)>rescap:return None # genuine abort, not negative
 best=None
 for z in range(1<<len(R)):
  vals=[D.get(restrict(R,z,B)) for B,D in fs]
  if any(v is None for v in vals):continue
  v=cost0+sum(vals)
  if best is None or v<best[0]:best=(v,z)
 if best is None:return False
 v,z=best;c=sysval(R,[(z>>i)&1 for i in range(len(R))],g)[0]
 for U,O,I,J,E,rep,costs in reversed(stack):
  alpha=ev(c,I);z=rep[alpha];assert costs[alpha]==E[ev(c,J)]
  c=sysval(O+U,[dot(c,u) for u in O]+[(z>>i)&1 for i in range(len(U))],g)[0]
 w=[pins.get(j,0) for j in range(m)]
 for j,i in enumerate(vs):w[i]=o1[j]^dot(c,f1[j])
 assert a.verify(F,a.mark(w)) and all(w[i]==b for i,b in pins.items())
 assert v==sum(b<<(m-1-j) for j,b in enumerate(w))
 return tuple(w)
for i in range(50):
 m=rng.randint(1,7);C=[]
 for j in range(rng.randrange(1,9)):
  V=rng.sample(range(m),rng.randrange(1,min(3,m)+1));C.append(tuple((v,rng.randrange(2)) for v in V))
 C.extend(((j,0),(j,1)) for j in range(m));F=a.encode(tuple(C));W=[w for w in itertools.product((0,1),repeat=m) if a.verify(F,a.mark(w))]
 for _ in range(3):
  pins={j:rng.randrange(2) for j in rng.sample(range(m),rng.randrange(m+1))}
  exp=[w for w in W if all(w[j]==b for j,b in pins.items())]
  w=solve(F,pins=pins);assert w==(min(exp) if exp else False);stats['pin_queries']+=1
 w=solve(F);assert w==(min(W) if W else False);stats['cases']+=1;stats['positive' if W else 'negative']+=1
# Large chain of genuine XOR state constraints and terminal parity condition.
for m in (8,16,32):
 C=[]
 for j in range(m):
  if j==0:C.extend(cl((0,m),lambda x:x[0]==x[1]))
  else:C.extend(cl((m+j-1,j,m+j),lambda x:x[0]^x[1]==x[2]))
 C.append(((2*m-1,1),))
 F=a.encode(tuple(C));w=solve(F);assert w is not None and w is not False
 assert w[:m]==(0,)*(m-1)+(1,) and w[m:]==(0,)*(m-1)+(1,)
 print('dense parity chain',m,'verified raw min',len(w))
print(stats)
# Weighted period warning: same feasible profile both bits, but costs differ.
assert {0,1}=={x^1 for x in (0,1)}
assert {0:0,1:8}[0]!={0:0,1:8}[1]
C=(((0,1),(1,1),(2,1)),((0,0),(1,0),(2,1)),
   ((0,1),(1,1),(3,1)),((0,0),(1,0),(3,1)),
   ((0,1),(4,1)),((1,1),(5,1)),((2,1),(4,0)),((3,1),(5,0)))
F=a.encode(C);W=[w for w in itertools.product((0,1),repeat=6) if a.verify(F,a.mark(w))]
before=stats['rescue'];w=solve(F);assert w==min(W)
print('actual coupled parity constraints raw min',w)
# Explicit actual pair trial: all objective coordinates owned by later exterior clauses.
F=a.encode((((0,1),(1,1),(2,1)),((0,0),(1,0),(2,1)),((0,1),(3,1)),((1,1),(4,1)),((2,1),(5,1))))
D=make(F);vs,o,K,g,CC,forms=D;owners={}
for i,cc in enumerate(a.parse(F)):
 for j,b in cc:owners[j]=i
fs=[]
for i,cc in enumerate(CC):
 U=basis(f for f,b in cc);table={}
 for z in range(1<<len(U)):
  if any(dot(z,repr_in(U,f))==b for f,b in cc):
   table[z]=sum((1<<(5-j))*(o[vs.index(j)]^dot(z,repr_in(U,forms[vs.index(j)]))) for j,h in owners.items() if h==i)
 fs.append((U,table))
p=profile(fs,(0,1),g);assert len(p[2])==3 and len(p[3])==2 and set(p[4].values())=={0}
print('paid objective-transparent local relation',len(p[2]),'to',len(p[3]),'rank')
