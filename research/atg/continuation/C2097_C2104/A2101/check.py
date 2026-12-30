import itertools,random
def add(B,v,t=0):
 while v:
  k=v.bit_length()-1
  if k not in B:B[k]=(v,t);return True,0
  w,s=B[k];v^=w;t^=s
 return False,t
def basis(V):
 B={}
 for v in V:add(B,v)
 return tuple(v for v,t in B.values())
def rank(V):return len(basis(V))
def xsum(V):
 x=0
 for y in V:x^=y
 return x
def coeff(A,v):
 B={}
 for i,w in enumerate(A):assert add(B,w,1<<i)[0]
 ok,t=add(B,v,0);assert not ok
 assert xsum(A[i] for i in range(len(A)) if (t>>i)&1)==v
 return t
def intersect(A,B):
 A=basis(A);B=basis(B);D={}
 for i,v in enumerate(A):assert add(D,v,1<<i)[0]
 out=[]
 for v in B:
  ok,t=add(D,v,0)
  if not ok and t:out.append(xsum(A[i] for i in range(len(A)) if (t>>i)&1))
 return basis(out)
def span_same(A,B):
 return rank(A)==rank(B)==rank(tuple(A)+tuple(B))
def generate(U):
 U=list(map(basis,U));m=len(U);assert m
 edge={}
 for i,j in itertools.combinations(range(m),2):edge[i,j]=intersect(U[i],U[j])
 parent=list(range(m))
 def root(i):
  while parent[i]!=i:i=parent[i]
  return i
 T=[]
 for i,j in sorted(edge,key=lambda ij:(-len(edge[ij]),ij)):
  a,b=root(i),root(j)
  if a!=b:parent[a]=b;T.append((i,j,edge[i,j]))
 assert len(T)==m-1
 start=[];rows=[];owner=[]
 for i,A in enumerate(U):
  start.append(len(rows));rows.extend(A);owner.extend([i]*len(A))
 D={};N=[]
 for k,v in enumerate(rows):
  ok,t=add(D,v,1<<k)
  if not ok:N.append(t)
 assert len(N)==len(rows)-rank(rows)
 for t in N:assert xsum(v for k,v in enumerate(rows) if (t>>k)&1)==0
 R=[]
 for i,j,E in T:
  for v in E:R.append((coeff(U[i],v)<<start[i])^(coeff(U[j],v)<<start[j]))
 assert rank(R)==len(R)
 for t in R:assert xsum(v for k,v in enumerate(rows) if (t>>k)&1)==0
 D={}
 for t in R:assert add(D,t)[0]
 extra=[]
 for t in N:
  if add(D,t)[0]:extra.append(t)
 delta=len(extra)
 assert delta==sum(map(len,U))-sum(len(E) for _,_,E in T)-rank(rows)
 assert rank(R+extra)==len(N)
 def direct(A):
  return intersect(tuple(v for i,V in enumerate(U) if i in A for v in V),tuple(v for i,V in enumerate(U) if i not in A for v in V))
 def predict(A):
  H=tuple(v for i,j,E in T if (i in A)!=(j in A) for v in E)
  return basis(H+tuple(xsum(v for k,v in enumerate(rows) if owner[k] in A and (t>>k)&1) for t in extra)),rank(H)
 adj=[[] for _ in U];hs=[[] for _ in U]
 for i,j,E in T:adj[i].append(j);adj[j].append(i);hs[i]+=list(E);hs[j]+=list(E)
 h=max(map(rank,hs));cuts=[]
 def tree(i,p):
  A={i};cuts.append(set(A))
  for j in sorted(adj[i]):
   if j==p:continue
   A|=tree(j,i);cuts.append(set(A))
  return A
 assert tree(0,-1)==set(range(m))
 w=0
 for A in cuts:
  X,hh=predict(A);Y=direct(A);assert span_same(X,Y) and len(X)<=hh+delta and hh<=h
  w=max(w,len(X))
 assert w<=h+delta
 opt=None;nc=0
 if m<=9:
  boundary={}
  for mask in range(1<<m):
   A={i for i in range(m) if (mask>>i)&1};X,hh=predict(A);Y=direct(A);assert span_same(X,Y) and len(X)<=hh+delta
   boundary[mask]=len(X);nc+=1
  best={0:0}
  for mask in range(1,1<<m):
   if mask.bit_count()==1:best[mask]=boundary[mask];continue
   rootbit=mask&-mask;opts=[];a=(mask-1)&mask
   while a:
    b=mask^a
    if b and (a&rootbit):opts.append(max(boundary[mask],best[a],best[b]))
    a=(a-1)&mask
   best[mask]=min(opts)
  opt=best[(1<<m)-1];assert opt<=w<=opt+delta
  if delta==0:assert w==opt==h
 return delta,h,w,opt,nc,rank(rows)
def dense_basis(n,seed):
 r=random.Random(seed);V=[1<<i for i in range(n)]
 for _ in range(8*n):
  i,j=r.sample(range(n),2);V[i]^=V[j]
 assert rank(V)==n
 return V
for m in (6,16,64):
 V=dense_basis(m+1,2101+m);U=[(V[i],V[i+1]) for i in range(m)]
 z=generate(U);assert z[0]==0 and z[2]==2
 print('dense chain',m,'delta,h,width,opt,cuts,global',z)
V=dense_basis(10,1);U=[tuple(V[:5])]+[(V[i],V[5+i]) for i in range(5)]
z=generate(U);assert z[0]==0 and z[2]==5
print('dense star',z)
V=dense_basis(3,2);U=[(V[0],),(V[1],),(V[0]^V[1],),(V[2],)]
z=generate(U);assert z[0]==1 and z[2]==1
print('defect triangle',z)
r=random.Random(2101);tot=zero=pos=0;maxgap=0
for _ in range(80):
 n=r.randrange(1,8);m=r.randrange(2,8);U=[tuple(r.randrange(1<<n) for _ in range(r.randrange(0,4))) for i in range(m)]
 d,h,w,o,c,g=generate(U);tot+=c;zero+=d==0;pos+=d>0;maxgap=max(maxgap,w-o)
print('random exact arbitrary cuts',tot,'zero defect',zero,'positive defect',pos,'max additive gap',maxgap)
def components(U):
 U=list(map(basis,U));rows=[];owner=[];p=list(range(len(U)))
 for i,A in enumerate(U):rows.extend(A);owner.extend([i]*len(A))
 def find(i):
  while p[i]!=i:i=p[i]
  return i
 D={}
 for k,v in enumerate(rows):
  ok,t=add(D,v,1<<k)
  if not ok:
   ids=sorted({owner[j] for j in range(len(rows)) if (t>>j)&1})
   for i in ids[1:]:p[find(i)]=find(ids[0])
 out={}
 for i in range(len(U)):out.setdefault(find(i),set()).add(i)
 return list(out.values())
r=random.Random(2102);count=0
for _ in range(80):
 n=r.randrange(1,8);m=r.randrange(2,8);U=[tuple(r.randrange(1<<n) for _ in range(r.randrange(0,4))) for i in range(m)]
 C=components(U)
 for mask in range(1<<m):
  S={i for i in range(m) if (mask>>i)&1}
  a=[v for i,V in enumerate(U) if i in S for v in V];b=[v for i,V in enumerate(U) if i not in S for v in V]
  zero=rank(a)+rank(b)==rank(a+b)
  assert zero==all(G<=S or not G&S for G in C);count+=1
print('canonical zero-cut partitions',count)
U=[]
for j in range(12):U.extend([(1<<(2*j),),(1<<(2*j+1),),((1<<(2*j))^(1<<(2*j+1)),)])
C=components(U);assert len(C)==12 and all(len(G)==3 for G in C)
print('disjoint defect triangles components',len(C),'global defect',12,'max local defect',1)
