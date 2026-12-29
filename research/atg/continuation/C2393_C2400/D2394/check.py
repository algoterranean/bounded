"""Graph 3-coloring using actual historical marked raw CNF/Val interface."""
from pathlib import Path
import sys,itertools,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
T,F,B=0,1,2

def vp(i,neg=0):return 3+2*i+neg
def neg(v):return 1-v if v<2 else vp((v-3)//2,1-(v-3)%2)

def parse(Fm):
 raw=P.unmark(Fm)
 if raw is None or len(raw)%3:return None
 ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
 n=max(1,len(ts));data={};i=0;d=0
 while i<len(ts):
  if ts[i]!=0:return None
  opener=i;prev=i;data[i]=('open',);i+=1
  while i<len(ts) and ts[i]!=1:
   if ts[i] not in (2,3):return None
   s=i;negative=int(ts[i]==3);i+=1;a=i
   while i<len(ts) and ts[i]==4:i+=1
   if i==a or i>=len(ts) or ts[i]!=5:return None
   name=i-a-1;d=max(d,name+1)
   data[s]=('lit',opener,prev,name,negative);prev=s;i+=1
  if i>=len(ts):return None
  data[i]=('close',prev);i+=1
 return n,d,data

def triples(n,data):
 out=[]
 for j in range(n):
  z=data.get(j,('idle',));y=vp(n+j);tt=[(T,F,F)]*3
  if z[0]=='open':tt[0]=(neg(y),)*3
  elif z[0]=='lit':
   _,r,prev,name,negative=z;x=vp(n+prev);l=vp(name,negative)
   tt=[(neg(x),y,y),(neg(l),y,y),(x,l,neg(y))]
  elif z[0]=='close':tt[0]=(vp(n+z[1]),)*3
  out.extend(tt)
 return out

def make(Fm):
 p=parse(Fm)
 if p is None:return None
 n,d,data=p;C=triples(n,data);v=3+28*n;E=set()
 def edge(a,b):
  assert a!=b and 0<=a<v and 0<=b<v
  E.add(tuple(sorted((a,b))))
 for x,y in ((T,F),(T,B),(F,B)):edge(x,y)
 for a in range(5*n):
  edge(vp(a),vp(a,1));edge(vp(a),B);edge(vp(a,1),B)
 for g,(x,y,z) in enumerate(C):
  u=vp(2*n+g)
  for h,lits in enumerate(((x,y,u),(neg(u),z,F))):
   verts=[3+10*n+6*g+3*h+i for i in range(3)]
   for a,b in itertools.combinations(verts,2):edge(a,b)
   for a,b in zip(verts,lits):edge(a,b)
 return n,d,data,C,v,E

def graphword(G):
 n,d,data,C,v,E=G
 A=bytearray(v*v)
 for a,b in E:A[a*v+b]=A[b*v+a]=1
 return P.mark(bytearray([1])*v+bytearray([0])+A)
def parse_graph(W):
 x=P.unmark(W)
 if x is None:return None
 try:v=x.index(0)
 except ValueError:return None
 R=x[v+1:]
 if len(R)!=v*v:return None
 E=set()
 for i in range(v):
  if R[i*v+i]:return None
  for j in range(i+1,v):
   if R[i*v+j]!=R[j*v+i]:return None
   if R[i*v+j]:E.add((i,j))
 return v,E

def check_graph(v,E,c):
 return len(c)==v and all(x in (0,1,2) for x in c) and all(c[a]!=c[b] for a,b in E)

def colorword(c):
 return P.mark(bytearray(b for a in c for b in N.bits(a,2)))
def check_graphword(W,cw):
 G=parse_graph(W);x=P.unmark(cw)
 if G is None or x is None or len(x)!=2*G[0]:return False
 return check_graph(*G,[2*x[i]+x[i+1] for i in range(0,len(x),2)])

def forward(G,w):
 n,d,data,C,v,E=G
 if len(w)!=d:return None
 c=[B]*v;c[T]=T;c[F]=F;c[B]=B
 def setbool(i,b):c[vp(i)]=T if b else F;c[vp(i,1)]=F if b else T
 for i in range(n):setbool(i,i<d and bool(w[i]))
 littruth={j:bool(w[z[3]])!=bool(z[4]) for j,z in data.items() if z[0]=='lit'}
 # actual bounded existential over earlier sign addresses of same clause
 for j in range(n):
  z=data.get(j,('idle',));p=z[0]=='lit' and any(k<=j and data[k][1]==z[1] and littruth[k] for k in littruth)
  setbool(n+j,p)
 for g,(x,y,z) in enumerate(C):
  u=2*n+g;setbool(u,c[x]!=T and c[y]!=T)
  for h,lits in enumerate(((x,y,vp(u)),(vp(u,1),z,F))):
   tv=[i for i,l in enumerate(lits) if c[l]==T];fv=[i for i,l in enumerate(lits) if c[l]==F]
   if not tv or not fv:return None
   verts=[3+10*n+6*g+3*h+i for i in range(3)]
   c[verts[tv[0]]]=F;c[verts[fv[0]]]=T
 return c

def reverse(G,c):
 n,d,data,C,v,E=G
 if not check_graph(v,E,c):return None
 assert len({c[T],c[F],c[B]})==3
 return tuple(int(c[vp(j)]==c[T]) for j in range(d))

def graph_cnf(v,E):
 out=[]
 for i in range(v):
  out.append(tuple((3*i+j,1) for j in range(3)))
  out.extend(((3*i+j,0),(3*i+k,0)) for j,k in itertools.combinations(range(3),2))
 for i,j in sorted(E):
  out.extend(((3*i+k,0),(3*j+k,0)) for k in range(3))
 return tuple(out)

# Exhaustive local gadget: all Boolean literals, both auxiliary values, all
# 3! permutations for each of the two triangles; no unseen local cases.
count=0
for x,y,z in itertools.product((T,F),repeat=3):
 ok=False
 for u in (T,F):
  for a,b in itertools.product(itertools.permutations((T,F,B)),repeat=2):
   works=all(c!=l for c,l in zip(a,(x,y,u))) and all(c!=l for c,l in zip(b,(1-u,z,F)))
   ok|=works;count+=1
   if works:assert x==T or y==T or z==T
 assert ok==(T in (x,y,z))

rng=random.Random(2394)
forms=[(),((),),(((0,1),),),(((0,1),),((0,0),)),(((4,1),(4,0)),),(((0,1),(1,0),(2,1),(3,0),(0,0)),)]
for _ in range(120):
 forms.append(tuple(tuple((rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(5))) for __ in range(rng.randrange(4))))
stats=dict(local_cases=count,raw_formulas=0,source_assignments=0,forward_colorings=0,permuted_reverse=0,explicit_graphs=0,reverse_cnf=0,malformed=0,invalid_color=0)
for ix,f in enumerate(forms):
 raw=N.encode_formula(f);fm=P.mark(raw);G=make(fm);assert G is not None
 n,d,data,C,v,E=G;stats['raw_formulas']+=1
 for w in itertools.product(range(2),repeat=d):
  src=N.raw_verify(raw,w);c=forward(G,w)
  stats['source_assignments']+=1
  assert bool(src)==(c is not None)
  if c is None:continue
  assert check_graph(v,E,c);stats['forward_colorings']+=1
  # anchor color names are not fixed in the target problem
  for perm in itertools.permutations(range(3)):
   cp=[perm[x] for x in c]
   wr=reverse(G,cp);assert wr==w and N.raw_verify(raw,wr);stats['permuted_reverse']+=1
  bad=c[:];bad[B]=bad[T];assert reverse(G,bad) is None;stats['invalid_color']+=1
  if ix<10:
   g=graphword(G);assert parse_graph(g)==(v,E)
   assert check_graphword(g,colorword(c));stats['explicit_graphs']+=1
   bad=g[:];bad[v+1]=1;assert parse_graph(bad) is None
  if ix==0:
   f2=graph_cnf(v,E);w2=tuple(int(c[i]==j) for i in range(v) for j in range(3))
   assert N.raw_verify(N.encode_formula(f2),w2);stats['reverse_cnf']+=1
for tokens in ((1,),(0,), (0,2,5,1),(0,2,4,1),(0,2,4,5),(0,7,1),(0,2,4,5,1,1)):
 raw=tuple(b for t in tokens for b in N.bits(t,3))
 assert make(P.mark(raw)) is None
 assert not any(N.raw_verify(raw,w) for d in range(5) for w in itertools.product(range(2),repeat=d))
 stats['malformed']+=1
print(stats)
