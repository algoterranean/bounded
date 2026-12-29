from pathlib import Path
p0=Path(__file__).resolve().parents[2]/'C2121_C2128/A2125/check.py';M0={'__file__':str(p0)};exec(p0.read_text().split('C=[[(1,0)]')[0],M0);globals().update({k:v for k,v in M0.items() if k not in ('__file__','__builtins__')})
def space(Bs):
 r={0}
 for b in Bs:r|={x^b for x in r}
 return r
def degree(d,R):
 for t in range(d+1):
  M=monomials(d,t)
  if B.solve([(phi(x,M),0) for x in R]+[(phi(0,M),1)]) is not None:return t
 return None
def coalesce(F):
 F=list(F)
 while True:
  pair=next(((i,j) for i in range(len(F)) for j in range(i) if span_eq(F[i][1],F[j][1])),None)
  if pair is None:return F
  i,j=pair;a,G=F[i];b,J=F[j]
  F=[z for k,z in enumerate(F) if k not in (i,j)]+[(a,dimbasis(list(G)+[a^b]))]
def periods(n,C,verify=True):
 P=B.structure(C);adj=P[2];loc=P[7];H=P[8];d=len(P[6]);ambient=tuple(1<<i for i in range(d));checks=0
 def common(Ks):
  z=ambient
  for K in Ks:z=B.intersect(z,K)
  return z
 def rec(i,parent,E):
  nonlocal checks
  ch=[(W,rec(j,i,W)) for j,W in adj[i] if j!=parent]
  T={b:[] for b in range(1<<len(E))}
  for a in range(1<<len(H[i])):
   L=[(v,(a>>k)&1) for k,v in enumerate(H[i])]
   def label(W):return sum(parity(B.coeff(H[i],v)&a)<<k for k,v in enumerate(W))
   V=tuple(loc[i]);F=[affine(L+[l],V,n) for l in C[i]]
   F=[x for x in F if x is not None]
   if not F:continue
   G=coalesce(F)
   R=set().union(*({b^x for x in space(J)} for b,J in F)) if verify else set()
   if verify:assert R==set().union(*({b^x for x in space(J)} for b,J in G))
   K=common([x[1] for x in G]);live=True
   for W,Q in ch:
    Z=Q[label(W)]
    if Z is None:live=False;break
    J,S=Z
    K=dimbasis(list(K)+list(J))
    if verify:R={r^s for r in R for s in S}
   if not live:continue
   if verify:assert all({r^x for r in R}==R for x in K);checks+=1
   T[label(E)].append((K,R))
  out={}
  for b,F in T.items():
   if not F:out[b]=None;continue
   K=common([k for k,r in F]);R=set().union(*(r for k,r in F))
   if verify:assert all({r^x for r in R}==R for x in K);checks+=1
   out[b]=(K,R)
  return out
 z=rec(0,-1,())[0]
 if z is None:return d,d,False,checks,set()
 K,R=z;Q=ann(K,d)
 def project(x):return sum(parity(x&v)<<i for i,v in enumerate(Q))
 if verify:
  RR={project(r) for r in R}
  assert (0 in RR)==(0 in R)
  assert len(R)==len(RR)*(1<<len(K))
  if d<=5:assert degree(d,R)==degree(len(Q),RR)
 return d,len(Q),None if not verify else 0 in R,checks,R
count=0
for d in range(1,4):
 for mask in range(1<<((1<<d)-1)):
  R={x for x in range(1,1<<d) if (mask>>(x-1))&1};t=degree(d,R);assert t is not None and len(R)>=(1<<t)-1;count+=1
 for t in range(d):
  R=set(range(1,1<<(t+1)));assert degree(d,R)==t+1
print('exhaustive cardinal and sharp flat controls',count)
def family(m,bad):
 C=[[(1,0)]]
 for i in range(m):
  x=1<<(2*i+1);y=x<<1
  C.extend([[(x,0),(1,1)],[(y,0),(1,1)], ([(x^y,1),(1,1)] if bad and i==0 else [(x^y,0),(x^y,1),(1,1)])])
 return C
for m in (2,5,8,32):
 for bad in (0,1):
  z=periods(2*m+1,family(m,bad),m<=8)
  print('shared-z family',m,bad,z[:4], 'support size finite control',len(z[-1]),flush=True)
  assert z[0:2]==(m,bad)
  if m<=8:assert z[2]==(not bad)
r=random.Random(2141);c=0;gains=0
for j in range(80):
 n=3;C=[[(r.randrange(8),r.randrange(2)) for _ in range(r.randrange(0,4))] for _ in range(r.randrange(1,6))]
 z=periods(n,C);sat=any(all(any(parity(x&v)==q for v,q in cl) for cl in C) for x in range(1<<n));assert z[2]==sat;c+=z[3];gains+=z[1]<z[0]
print('random period checks',80,c,'strict quotient gains',gains)
