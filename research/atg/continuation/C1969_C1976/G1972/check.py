"""Affine live-interface reachability with actual raw graph and marked projection."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1953_C1960/Z1955/check.py'
ns={'__file__':str(p),'__name__':'z1955_support'}
exec(p.read_text().split('for _ in range(70):')[0],ns)
a,make,basis,intersection,affine,dot=map(ns.get,('a','make','basis','intersection','affine','dot'))
rng=random.Random(1972)
def solve(rows,rhs,g):
 return affine([[(x>>j)&1 for j in range(g)] for x in rows],rhs,g,2)
def consistency(rows,rhs):
 B={}
 for x,b in zip(rows,rhs):
  while x:
   j=x.bit_length()-1
   if j in B:
    q,c=B[j];x^=q;b^=c
   else:B[j]=(x,b);break
  if not x and b:return False
 return True
class Graph:
 def __init__(self,F):
  self.C=a.parse(F);self.nodes=[('A',)];self.root=0
  for i,c in reversed(list(enumerate(self.C))):
   old=self.root;self.root=len(self.nodes);self.nodes.append(('C',i))
   for j,b in reversed(c):
    t=self.root;self.root=len(self.nodes);self.nodes.append(('v',j,t,old) if b else ('v',j,old,t))
 def cuts(self,forms,g):
  P=[() for _ in self.nodes];S=[() for _ in self.nodes];reachable={self.root}
  for v in range(self.root,-1,-1):
   if v not in reachable or self.nodes[v][0]!='v':continue
   _,j,l,h=self.nodes[v]
   for w in (l,h):P[w]=basis(P[w]+P[v]+(forms[j],));reachable.add(w)
  for v,n in enumerate(self.nodes):
   if n[0]=='v':
    _,j,l,h=n;S[v]=basis((forms[j],)+S[l]+S[h])
  I=[intersection(P[v],S[v],g) if v in reachable else () for v in range(len(P))]
  return P,S,I
 def eval(self,w):
  v=self.root
  while self.nodes[v][0]=='v':
   _,j,l,h=self.nodes[v];v=(l,h)[w[j]]
  return v
 def reach(self,desc,pins,targets,cap=8):
  vs,o,K,g,C,fs=desc;loc={v:i for i,v in enumerate(vs)}
  rows=[fs[loc[j]] for j in pins if j in loc];rhs=[pins[j]^o[loc[j]] for j in pins if j in loc]
  rr=solve(rows,rhs,g)
  if rr is None:return None,0
  off,kern=rr;off=sum(b<<j for j,b in enumerate(off));ker=[sum(b<<j for j,b in enumerate(v)) for v in kern];q=len(ker)
  forms={v:sum(dot(fs[i],k)<<j for j,k in enumerate(ker)) for i,v in enumerate(vs)}
  offsets={v:o[i]^dot(fs[i],off) for i,v in enumerate(vs)}
  P,S,I=self.cuts(forms,q);h=max(map(len,I));assert h<=cap
  states={self.root:{0:[]}}
  for v in range(self.root,-1,-1):
   if v not in states:continue
   for sa,path in list(states[v].items()):
    if self.nodes[v][0]!='v':
     if v not in targets:continue
     rr2=solve([forms[j] for j,b in path],[b^offsets[j] for j,b in path],q);assert rr2 is not None
     x=sum(b<<j for j,b in enumerate(rr2[0]));w=[pins.get(j,0) for j in range(a.width(self.C))]
     for j in vs:w[j]=offsets[j]^dot(forms[j],x)
     assert all(w[j]==b for j,b in pins.items()) and self.eval(w) in targets
     return tuple(w),h
    _,j,l,r=self.nodes[v]
    for bit,w in enumerate((l,r)):
     for sb in range(1<<len(I[w])):
      rr=I[v]+(forms[j],)+I[w]
      bv=[(sa>>i)&1 for i in range(len(I[v]))]+[bit^offsets[j]]+[(sb>>i)&1 for i in range(len(I[w]))]
      if consistency(rr,bv):states.setdefault(w,{}).setdefault(sb,path+[(j,bit)])
  return None,h
 def minimum(self,desc,cap=8):
  w,h=self.reach(desc,{}, {0},cap);mx=h
  if w is None:return None,mx
  p={}
  for j in range(len(w)):
   w,h=self.reach(desc,p|{j:0},{0},cap);mx=max(mx,h);p[j]=0 if w is not None else 1
  return tuple(p.values()),mx
def cl(ids,ok):
 return tuple(tuple((i,1-b) for i,b in zip(ids,x)) for x in itertools.product((0,1),repeat=len(ids)) if not ok(x))
def audit(F,exhaustive=True):
 d=make(F);G=Graph(F)
 if d is None:return (0,0,0)
 vs,o,K,g,C,fs=d;forms=dict(zip(vs,fs));P,S,I=G.cuts(forms,g)
 base=max(map(len,I))
 # source split-pin condition (for every occurring coordinate at every nonterminal).
 for v,n in enumerate(G.nodes):
  if n[0]=='v':
   for f in fs:assert len(basis(P[v]+(f,)))==len(P[v]) or len(basis(S[v]+(f,)))==len(S[v])
 w,h=G.minimum(d,base)
 assert h<=base
 if w is not None:assert a.verify(F,a.mark(w))
 if exhaustive:
  n=a.width(a.parse(F));W=[x for x in itertools.product((0,1),repeat=n) if a.verify(F,a.mark(x))]
  assert w==(min(W) if W else None)
  for _ in range(6):
   p={j:rng.randrange(2) for j in rng.sample(range(n),rng.randrange(n+1))}
   x,k=G.reach(d,p,{0},base);assert k<=base and (x is not None)==any(all(y[j]==b for j,b in p.items()) for y in W)
 return base,h,max(map(int.bit_count,fs),default=0)
stats=[]
for _ in range(40):
 m=rng.randrange(1,7);C=[]
 for j in range(rng.randrange(1,7)):
  V=rng.sample(range(m),rng.randrange(1,min(3,m)+1));C.append(tuple((i,rng.randrange(2)) for i in V))
 C.extend(((i,0),(i,1)) for i in range(m));stats.append(audit(a.encode(tuple(C))))
print('small',len(stats),'max initial/pinned width',max(x[0] for x in stats),max(x[1] for x in stats))
for m in (6,10,16):
 C=[]
 # producer raw source: each XOR state depends on all prior independent seeds.
 for j in range(m):
  if j==0:C.extend(cl((0,m),lambda x:x[0]==x[1]))
  else:C.extend(cl((m+j-1,j,m+j),lambda x:x[0]^x[1]==x[2]))
  C.append(((m+j,0),(j,1),(m+j,1))) # harmless explicit raw occurrence
 C.append(((2*m-1,1),))
 F=a.encode(tuple(C));print('trace',m,'raw bits',len(F),'initial/pinned/dense',audit(F,False))
# Large raw cut with many distinct raw names all constrained to one affine bit.
for m in (12,24,48):
 C=[((j,0),(j,1)) for j in range(m)]
 for j in range(1,m):C.extend(cl((0,j),lambda x:x[0]==x[1]))
 C.extend(((j,0),(j,1)) for j in range(m));C.append(((0,1),(m,1)))
 F=a.encode(tuple(C));G=Graph(F);d=make(F);assert d is not None
 rawP,rawS,rawI=G.cuts({j:1<<j for j in range(m+1)},m+1)
 rw=max(map(len,rawI));assert rw>=m
 print('alias',m,'raw width',rw,'affine/pinned/dense',audit(F,False))
