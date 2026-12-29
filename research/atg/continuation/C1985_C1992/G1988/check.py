"""Genuine raw lex-preserving bounded-occurrence normalization and pure-peel barrier."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1961_C1968/D1962/normalize.py'
ns={'__file__':str(p),'__name__':'d1962_support'}
exec(p.read_text().split('rnd=random.Random(1962);')[0],ns)
a,tidy,gates,split,dense,shape,old=map(ns.get,('a','tidy','gates','split','dense','shape','normalize'))
rng=random.Random(1988)
def normalize(F):
 C=a.parse(F);n=a.width(C);C=tidy(C)
 if () in C or any(len(c)==1 and ((c[0][0],1-c[0][1]),) in C for c in C):return a.encode(ns['FALSE']),None
 # Keep original full raw positions including names dropped by tautological cleanup.
 # Existing OR generator allocates new gate names above the maximum occurring
 # coordinate, so reserve all original positions through harmless temporary tautologies.
 E,G=gates(C+tuple(((j,0),(j,1)) for j in range(n)))
 E=tidy(E);N=max([n-1]+[v for c in E for v,b in c])+1
 U=[];unitaux=[]
 for c in E:
  if len(c)!=1:U.append(c);continue
  l=c[0];z=N;N+=1;unitaux.append(z)
  U.extend(((l,(z,1)),(l,(z,0)),((l[0],1-l[1]),(z,1))))
 # Balance polarity, including absent original positions. Complement gadget
 # y=not x ensures deterministic lift even for formerly pure/free x.
 pol={}
 for c in U:
  for v,b in c:pol.setdefault(v,set()).add(b)
 bal=[]
 for v in range(N):
  if len(pol.get(v,set()))==2:continue
  y=N+len(bal);bal.append((v,y));U.extend((((v,1),(y,1)),((v,0),(y,0))))
 T,cp=split(tuple(U));first=[cp[j][0] for j in range(n)]
 us=first+sorted({v for c in T for v,b in c}-set(first));mp={v:i for i,v in enumerate(us)}
 D=tidy(tuple(tuple((mp[v],b) for v,b in c) for c in T))
 rep=tuple(mp[cp[j][0]] for j in range(n));assert rep==tuple(range(n))
 return a.encode(D),(n,G,unitaux,bal,cp,us,rep)
def forward(I,w):
 n,G,ua,bal,cp,us,rep=I;x=dict(enumerate(a.unmark(w)));assert len(x)==n
 for v,s,y,t,z in G:x[z]=int(x[v]==s or x[y]==t)
 for v in ua:x[v]=1
 for v,y in bal:x[y]=1-x[v]
 yy={i:x[v] for v,cs in cp.items() for i in cs}
 return a.mark(tuple(yy[i] for i in us))
def back(I,z):return a.mark(tuple(a.unmark(z)[j] for j in I[-1]))
def cost(I,z):
 b=a.unmark(z);n=I[0]
 return sum(b[j]<<(n-1-i) for i,j in enumerate(I[-1]))
def assertshape(H,I):
 m=shape(H)
 if I is not None:
  C=a.parse(H);assert all(len(c) in (2,3) for c in C)
  for j in range(m):assert {b for c in C for v,b in c if v==j}=={0,1}
 assert normalize(H)[0]==H
 return m
S=dict(fixtures=0,forward=0,backward=0,exhaustive=0,large=0,pure_barrier=0)
for _ in range(80):
 n=rng.randint(1,6);C=[]
 for i in range(rng.randrange(1,9)):
  C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(n),rng.randrange(1,n+1))))
 C.append(((n-1,0),(n-1,1)));F=a.encode(tuple(C));H,I=normalize(F);m=assertshape(H,I)
 W=[a.mark(w) for w in itertools.product((0,1),repeat=n) if a.verify(F,a.mark(w))]
 if I is None:assert not W
 else:
  for w in W:
   z=forward(I,w);assert a.verify(H,z) and back(I,z)==w
   assert cost(I,z)==sum(b<<(n-1-i) for i,b in enumerate(a.unmark(w)));S['forward']+=1
 if m<=12:
  Z=[a.mark(z) for z in itertools.product((0,1),repeat=m) if a.verify(H,a.mark(z))]
  if I:
   assert {back(I,z) for z in Z}==set(W)
   for z in Z:assert forward(I,back(I,z))==z;S['backward']+=1
   if Z:
    assert back(I,min(Z,key=lambda z:cost(I,z)))==min(W,key=a.unmark)
    assert back(I,min(Z,key=a.unmark))==min(W,key=a.unmark)
  else:assert not Z
  S['exhaustive']+=1
 S['fixtures']+=1
for n in (8,16,32):
 C=[tuple((j,1) for j in range(n))]+[((0,1),(j,1)) for j in range(1,n)]
 F=a.encode(tuple(C));H,I=normalize(F);assertshape(H,I);w=a.mark((1,)*n);z=forward(I,w);assert a.verify(H,z) and back(I,z)==w;S['large']+=1
for i in range(30):
 n=rng.randint(1,5);C=[tuple((v,rng.randrange(2)) for v in rng.sample(range(n),rng.randrange(1,n+1))) for _ in range(rng.randrange(1,8))]
 C.append(((n-1,0),(n-1,1)));F=a.encode(C)
 G=a.encode(tuple(((0,1),)+tuple((v+1,b) for v,b in c) for c in C))
 H,I=old(G);assert not a.parse(H) and I is not None
 vals=[w for w in itertools.product((0,1),repeat=n+1) if a.verify(G,a.mark(w))]
 sat=any(a.verify(F,a.mark(w)) for w in itertools.product((0,1),repeat=n))
 assert bool(min(vals)[0])==(not sat)
 S['pure_barrier']+=1
print(S)
