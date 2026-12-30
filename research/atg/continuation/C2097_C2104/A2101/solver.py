import sys,itertools,random,importlib.util
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2089_C2096/A2093/check.py';s=importlib.util.spec_from_file_location('a2093',p);A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def join(C):
 U=[A.spans([c]) for c in C];m=len(C);edges={}
 for i,j in itertools.combinations(range(m),2):edges[i,j]=A.intersect(U[i],U[j])
 p=list(range(m))
 def f(i):
  while p[i]!=i:i=p[i]
  return i
 T=[];adj=[[] for _ in C]
 for i,j in sorted(edges,key=lambda e:(-len(edges[e]),e)):
  a,b=f(i),f(j)
  if a!=b:
   p[a]=b;T.append((i,j,edges[i,j]));adj[i].append(j);adj[j].append(i)
 defect=sum(map(len,U))-sum(len(E) for _,_,E in T)-len(A.spans(C))
 assert defect==0
 def node(i,prev):
  z=i
  for j in sorted(adj[i]):
   if j!=prev:z=(z,node(j,i))
  return z
 return node(0,-1),T
def solve(E):
 B={}
 for v,r in E:
  while v:
   k=v.bit_length()-1
   if k not in B:B[k]=(v,r);break
   w,t=B[k];v^=w;r^=t
  if not v and r:return None
 x=0
 for k,(v,r) in sorted(B.items()):
  if ((x&v).bit_count()&1)!=r:x|=1<<k
 return x
def generated_dp(C,n,certify=False):
 root,T=join(C);maxw=0;local=[]
 def bound(ids):return A.basis(v for i,j,E in T if (i in ids)!=(j in ids) for v in E)
 if certify:cert=A.Cert(n,C);R=cert.R
 def recurse(node):
  nonlocal maxw
  if isinstance(node,int):
   ids={node};I=bound(ids);maxw=max(maxw,len(I));reach={}
   for a in A.labels(I):
    lit=next(((v,b) for v,b in C[node] if A.consistent(A.eq(I,a)+[(v,b)])),None)
    if lit is not None:reach[a]=[lit]
   if certify:
    U=cert.U(I,reach);E={}
    for a in A.labels(I):
     if a not in reach:E=cert.vp(E,cert.local_pair(A.eq(I,a),node))
    assert cert.calc(E)==U
    return ids,I,reach,U,E
   return ids,I,reach,None,None
  ids1,I1,ra,U1,E1=recurse(node[0]);ids2,I2,rb,U2,E2=recurse(node[1]);ids=ids1|ids2;I=bound(ids);maxw=max(maxw,len(I))
  reach={}
  for c in A.labels(I):
   for a,b in itertools.product(ra,rb):
    if A.consistent(A.eq(I,c)+A.eq(I1,a)+A.eq(I2,b)):
     reach[c]=ra[a]+rb[b];break
  if certify:
   U=cert.U(I,reach);E={}
   for c in A.labels(I):
    if c not in reach:
     for a,b in itertools.product(ra,rb):E=cert.vp(E,cert.local_pair(A.eq(I,c)+A.eq(I1,a)+A.eq(I2,b)))
   assert U==R.plus(R.mul(U,U1),R.times(U,R.plus(R.one,U1),U2),cert.calc(E));local.append(1)
   E=cert.vp(E,cert.vm(U,E1),cert.vm(R.mul(U,R.plus(R.one,U1)),E2));assert cert.calc(E)==U
   return ids,I,reach,U,E
  return ids,I,reach,None,None
 ids,I,re,U,E=recurse(root);assert not I and len(ids)==len(C)
 x=solve(re[()]) if () in re else None
 if x is not None:assert all(any(((x&v).bit_count()&1)==b for v,b in c) for c in C)
 if certify and x is None:assert cert.calc(E)==R.one
 return x,maxw,(cert.local,len(local)) if certify else None
def dense(n):
 r=random.Random(2111+n);V=[1<<i for i in range(n)]
 for _ in range(8*n):
  i,j=r.sample(range(n),2);V[i]^=V[j]
 return V
for n in (3,16,64):
 V=dense(n)
 for sat in (False,True):
  C=[[(V[0],1)]]
  for u,v in zip(V,V[1:]):C.extend([[(u,0),(v,1)],[(u,1),(v,0)]])
  C.append([(V[-1],int(sat))])
  x,w,checks=generated_dp(C,n,n==3)
  assert (x is not None)==sat and w==2
  print('generated affine formula',n,'rank',len(A.spans(C)),'cut',w,'SAT',sat,'local algebra',checks)
