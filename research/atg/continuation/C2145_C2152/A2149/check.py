from pathlib import Path
base=Path(__file__).resolve().parents[2];p=base/'C2137_C2144/A2141/check.py';D={'__file__':str(p.resolve())};exec(p.read_text().split('count=0')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
A={};exec((base/'C2089_C2096/A2093/check.py').read_text().split('for n in (3,5):')[0],A)
class Node:
 def __init__(self,kind,K,base=None,kids=(),data=None):
  self.kind=kind;self.K=tuple(K);self.base=base;self.kids=tuple(kids);self.data=data
def split(K,x):
 c=A['span_coeff']([(v,0) for v in K],(x,0));assert c is not None
 return c
def inspan(K,x):return len(dimbasis(list(K)+[x]))==len(K)
def solveq(n,C,force=False):
 P=B.structure(C);adj=P[2];loc=P[7];H=P[8];d=len(P[6]);ambient=tuple(1<<i for i in range(d));stats=[0]*6
 def un(F):
  F=list(F)
  if not F:return None
  while True:
   pair=next(((i,j) for i in range(len(F)) for j in range(i) if F[i].base is not None and F[j].base is not None and span_eq(F[i].K,F[j].K)),None)
   if pair is None:break
   i,j=pair;a,b=F[i],F[j]
   w=Node('affunion',dimbasis(list(a.K)+[a.base^b.base]),a.base,(a,b))
   F=[z for k,z in enumerate(F) if k not in (i,j)]+[w];stats[0]+=1
  if len(F)==1:return F[0]
  K=ambient
  for z in F:K=B.intersect(K,z.K)
  return Node('union',K,None,F)
 def plus(a,b):
  return Node('sum',dimbasis(list(a.K)+list(b.K)),None if a.base is None or b.base is None else a.base^b.base,(a,b))
 def build(i,p,E):
  kids=[(W,build(j,i,W)) for j,W in adj[i] if j!=p];out={b:[] for b in range(1<<len(E))}
  for a in range(1<<len(H[i])):
   L=[(v,(a>>k)&1) for k,v in enumerate(H[i])]
   def label(W):return sum(parity(B.coeff(H[i],v)&a)<<k for k,v in enumerate(W))
   V=tuple(loc[i]);F=[]
   for l in C[i]:
    z=affine(L+[l],V,n)
    if z is not None:F.append(Node('leaf',z[1],z[0],data=(i,L+[l],V)))
   st=un(F)
   if st is None:continue
   for W,Q in kids:
    z=Q[label(W)]
    if z is None:st=None;break
    st=plus(st,z)
   if st is not None:out[label(E)].append(st)
  return {b:un(v) for b,v in out.items()}
 root=build(0,-1,())[0]
 if root is None:return None,d,d,stats
 Q=ann(root.K,d);delta=len(Q);N=1<<delta
 def proj(x):return sum(parity(x&v)<<i for i,v in enumerate(Q))
 def raw(w):return w[0]
 def rawpick(z,s):
  assert z.base is not None and inspan(z.K,s^z.base)
  if z.kind=='leaf':
   i,L,V=z.data;eqs=L+[(v,(s>>k)&1) for k,v in enumerate(V)]
   assert B.solve(eqs) is not None;stats[1]+=1
   return (s,eqs)
  if z.kind=='affunion':
   k=next(k for k,c in enumerate(z.kids) if inspan(c.K,s^c.base));stats[2]+=1
   return (s,k,rawpick(z.kids[k],s))
  assert z.kind=='sum'
  a,b=z.kids;c=split(a.K+b.K,s^a.base^b.base);u=xs(v for i,v in enumerate(a.K) if c>>i&1)
  return (s,rawpick(a,a.base^u),rawpick(b,s^a.base^u))
 memo={}
 def support(z):
  if z in memo:return memo[z]
  if z.base is not None:S={proj(z.base)^x for x in space(dimbasis(proj(v) for v in z.K))}
  elif z.kind=='union':S=set().union(*(support(c) for c in z.kids))
  else:S=B.conv(*(support(c) for c in z.kids),N);stats[3]+=1
  memo[z]=S;return S
 def pick(z,q):
  if z.base is not None:
   c=split(tuple(proj(v) for v in z.K),q^proj(z.base));s=z.base^xs(v for i,v in enumerate(z.K) if c>>i&1)
   return rawpick(z,s)
  if z.kind=='union':
   k=next(i for i,c in enumerate(z.kids) if q in support(c));w=pick(z.kids[k],q);return (raw(w),k,w)
  a,b=z.kids;u=next(x for x in support(a) if x^q in support(b));wa,wb=pick(a,u),pick(b,u^q);return (raw(wa)^raw(wb),wa,wb)
 def shift(z,w,k):
  assert inspan(z.K,k);stats[4]+=1;s=raw(w)^k
  if z.base is not None:return rawpick(z,s)
  if z.kind=='union':
   c=z.kids[w[1]];return (s,w[1],shift(c,w[2],k))
  a,b=z.kids;c=split(a.K+b.K,k);u=xs(v for i,v in enumerate(a.K) if c>>i&1)
  return (s,shift(a,w[1],u),shift(b,w[2],k^u))
 def collect(z,w):
  if z.kind=='leaf':return w[1]
  if z.kind in ('union','affunion'):return collect(z.kids[w[1]],w[2])
  return collect(z.kids[0],w[1])+collect(z.kids[1],w[2])
 if 0 not in support(root):return None,d,delta,stats
 w=pick(root,0);assert proj(raw(w))==0
 if force and root.K and raw(w)==0:w=shift(root,w,root.K[0])
 stats[5]=int(raw(w)!=0)
 w=shift(root,w,raw(w));assert raw(w)==0
 x=B.solve(collect(root,w));assert x is not None and all(any(parity(x&v)==b for v,b in c) for c in C)
 return x,d,delta,stats
def family(m,bad):
 C=[[(1,0)]]
 for i in range(m):
  x=1<<(2*i+1);y=x<<1
  C.extend([[(x,0),(1,1)],[(y,0),(1,1)], ([(x^y,1),(1,1)] if bad and i==0 else [(x^y,0),(x^y,1),(1,1)])])
 return C
for m in (2,8,32):
 for b in (0,1):
  x,d,q,s=solveq(2*m+1,family(m,b),True);assert (x is None)==bool(b) and (d,q)==(m,b)
  if not b:assert s[-1]==1
  print('constructive shared-z',m,b,x,d,q,s,flush=True)
r=random.Random(2149);tot=[0]*6;gain=0;newgain=0
for j in range(100):
 n=4;C=[[(r.randrange(16),r.randrange(2)) for _ in range(r.randrange(0,4))] for _ in range(r.randrange(1,7))]
 x,d,q,s=solveq(n,C,True);truth=any(all(any(parity(z&v)==b for v,b in c) for c in C) for z in range(1<<n));assert truth==(x is not None)
 old=periods(n,C);assert old[0]==d and q<=old[1];gain+=q<d;newgain+=q<old[1];tot=[a+b for a,b in zip(tot,s)]
 if q<old[1]:print('strict global period gain',C,old[:3],(x,d,q),flush=True)
print('100 random controls',tot,'quotient gains',gain,'beyond A2141',newgain)
C=[[(1,0),(1,1)],[(2,0),(1,1)],[(2,1),(1,0)],[(4,0)],[(4,0),(1,1)],[(6,0),(1,0)],[(6,0),(1,1)]]
old=periods(3,C);z=solveq(3,C,True);assert old[:3]==(1,1,True) and z[0] is not None and z[1:3]==(1,0);print('strict global affine union',old[:3],z)
