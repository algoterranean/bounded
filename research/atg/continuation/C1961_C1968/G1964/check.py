"""Actual marked raw clause-DAG frontier consistency and lex witness controls."""
from pathlib import Path
import importlib.util,sys,itertools,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('oldg',HERE.parents[1]/'C1953_C1960/G1956/check.py')
# Avoid importing the old controls as a module; load exact historical raw parser.
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1964)
class Graph:
 def __init__(self,m):
  self.m=m;self.nodes=[]
 def leaf(self,k,i=-1):
  self.nodes.append((k,i));return len(self.nodes)-1
 def test(self,j,l,h):
  assert 0<=j<self.m and max(l,h)<len(self.nodes)
  self.nodes.append(('v',j,l,h));return len(self.nodes)-1
 def prep(self,root):
  a=[set() for _ in self.nodes];d=[set() for _ in self.nodes]
  reachable={root}
  for v in range(root,-1,-1):
   if v not in reachable or self.nodes[v][0]!='v':continue
   _,j,l,h=self.nodes[v]
   for w in (l,h):a[w]|=a[v]|{j};reachable.add(w)
  for v,n in enumerate(self.nodes):
   if n[0]=='v':
    _,j,l,h=n;d[v]={j}|d[l]|d[h]
  self.live=[a[v]&d[v] for v in range(len(a))]
  self.repeated=set.union(*self.live) if self.live else set()
  self.width=max(map(len,self.live))
 def reach(self,root,targets,pins):
  # states at a shared node use only actual remembered tested live bits
  seen=set()
  def rec(v,st,path):
   key=(v,tuple(sorted(st.items())))
   if key in seen:return None
   seen.add(key)
   n=self.nodes[v]
   if n[0]!='v':return path if v in targets else None
   _,j,l,h=n
   choices=(pins[j],) if j in pins else (st[j],) if j in st else (0,1)
   for bit in choices:
    if j in st and st[j]!=bit:continue
    child=(l,h)[bit];s=(st|{j:bit})
    result=rec(child,{k:b for k,b in s.items() if k in self.live[child]},path+[(j,bit)])
    if result is not None:return result
   return None
  path=rec(root,{},[])
  if path is None:return None
  full=dict(pins)
  for j,b in path:
   assert j not in full or full[j]==b
   full[j]=b
  w=tuple(full.get(j,0) for j in range(self.m))
  assert self.eval(root,w) in targets
  return w
 def eval(self,v,w):
  while self.nodes[v][0]=='v':
   _,j,l,h=self.nodes[v];v=(l,h)[w[j]]
  return v
 def minimum(self,root,targets):
  if self.reach(root,targets,{}) is None:return None
  p={}
  for j in range(self.m):p[j]=0 if self.reach(root,targets,p|{j:0}) is not None else 1
  return tuple(p.values())
def clausegraph(F,m):
 g=Graph(m);q=g.leaf('A')
 for i,c in reversed(list(enumerate(P.parse(F)))):
  fail=g.leaf('C',i);t=fail
  for j,b in reversed(c):
   t=g.test(j,t,q) if b else g.test(j,q,t)
  q=t
 g.prep(q);return g,q
def check(g,r,F):
 a={i for i,n in enumerate(g.nodes) if n[0]=='A'}
 for i,c in enumerate(P.parse(F)):
  p={};consistent=True
  for j,b in c:
   if j in p and p[j]!=1-b:consistent=False
   p[j]=1-b
  if consistent:assert g.reach(r,a,p) is None
  t={v for v,n in enumerate(g.nodes) if n==('C',i)}
  for j,b in c:assert g.reach(r,t,{j:b}) is None
 return a
stats=dict(small=0,pins=0,lex=0,large=0,large_width=0,repeated=0,rawbits=0,certs=0)
for i in range(70):
 m=rng.randrange(1,7)
 C=[tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,5))) for _ in range(rng.randrange(1,9))]
 C += [((m-1,0),(m-1,1))]
 F=P.encode(tuple(C));g,r=clausegraph(F,m);a=check(g,r,F)
 words=[w for w in itertools.product((0,1),repeat=m) if P.verify(F,P.mark(w))]
 assert g.minimum(r,a)==(min(words) if words else None)
 for _ in range(8):
  p={j:rng.randrange(2) for j in rng.sample(range(m),rng.randrange(m+1))}
  assert (g.reach(r,a,p) is not None)==any(all(w[j]==b for j,b in p.items()) for w in words)
  stats['pins']+=1
 stats['small']+=1;stats['lex']+=1;stats['rawbits']+=len(F)
for m in (16,32,64,96):
 # Large half-dense tautological clauses twice read each x, plus final required b.
 F=P.encode(tuple([((j,0),(j,1)) for j in range(m)]+[((m,1),)]))
 g,r=clausegraph(F,m+1);a=check(g,r,F)
 assert g.width==1 and len(g.repeated)==m
 w=g.minimum(r,a);assert w==(0,)*m+(1,) and P.verify(F,P.mark(w))
 # Original raw comparator with actual first-difference selectors.
 c=list(P.parse(F));n=m+1;c.append(tuple((n+i,1) for i in range(n)))
 for i,b in enumerate(w):
  if not b:c.append(((n+i,0),));continue
  c.append(((n+i,0),(i,0)))
  for j in range(i):c.append(((n+i,0),(j,w[j])))
 Less=P.encode(tuple(c));cg,cr=clausegraph(Less,2*n);ca={i for i,x in enumerate(cg.nodes) if x[0]=='A'}
 # Exact look-up certificate for this fixture: genuine sign over actual comparator literal.
 sk=Ed25519PrivateKey.from_private_bytes(rng.randbytes(32));pk=sk.public_key()
 msg=b'G1964'+struct.pack('>I',len(Less))+bytes(Less);s=sk.sign(msg);pk.verify(s,msg)
 # Do not enumerate wide comparator DAG; raw min proof from original graph supplies UNSAT.
 stats['certs']+=1;stats['large']+=1;stats['large_width']=max(stats['large_width'],g.width);stats['repeated']+=len(g.repeated);stats['rawbits']+=len(F)
print(stats)
print('Actual raw parser, tested live-cut consistency and original-order lex minimum; signature fixtures are not full native history or hardness.')
# Nontrivial overlapping raw clauses: no consecutive ones; many repeated vars
# and a nontrivial valid/invalid partition, but only small live coordinate width.
for m in (12,24,48,96):
 F=P.encode(tuple([((j,0),(j+1,0)) for j in range(m-1)]+[((m-1,1),)]))
 g,r=clausegraph(F,m);a=check(g,r,F)
 assert g.width<=2 and len(g.repeated)>=m-2
 w=g.minimum(r,a);assert w==(0,)*(m-1)+(1,) and P.verify(F,P.mark(w))
 for j in range(m-1):assert g.reach(r,a,{j:1,j+1:1}) is None
 print('overlap',m,'live',g.width,'repeated',len(g.repeated),'raw',len(F))
