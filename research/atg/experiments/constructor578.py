import random,itertools
R=random.Random(578)
def run(v,w):return (v<<len(w))|int(w or '0',2)
def solve(n,eq,neq,ineq,lower,bits):
 adj=[[] for _ in range(n)]
 for i,u,j,v in eq:
  k=min(len(u),len(v))
  if k and u[-k:]!=v[-k:]:return None
  if len(u)>=len(v):a,b,w=i,j,u[:len(u)-len(v)]
  else:a,b,w=j,i,v[:len(v)-len(u)]
  adj[a].append((b,w,1));adj[b].append((a,w,-1))
 comp=[None]*n;off=[None]*n;words=[None]*n;groups=[]
 for i in range(n):
  if off[i] is not None:continue
  todo=[i];off[i]=0;members=[]
  while todo:
   a=todo.pop();members.append(a)
   for j,w,s in adj[a]:
    d=off[a]+s*len(w)
    if off[j] is None:off[j]=d;todo.append(j)
    elif off[j]!=d:return None
  c=len(groups);groups.append(members)
  shift=min(off[x] for x in members)
  for x in members:off[x]-=shift;comp[x]=c
  r=min(members,key=lambda x:off[x]);words[r]='';todo=[r]
  while todo:
   a=todo.pop()
   for j,w,s in adj[a]:
    if s==1:v=words[a]+w
    else:
     if w and not words[a].endswith(w):return None
     v=words[a][:-len(w)] if w else words[a]
    assert len(v)==off[j]
    if words[j] is None:words[j]=v;todo.append(j)
    elif words[j]!=v:return None
 for i,u,j,v in neq:
  if comp[i]==comp[j] and words[i]+u==words[j]+v:return None
 g=len(groups);edges=[(comp[i],comp[j],c+off[i]+len(u)-off[j]-len(v)) for i,u,j,v,c in ineq]
 L=[1]*g
 for i,u,z in lower:L[comp[i]]=max(L[comp[i]],z-off[i]-len(u))
 for t in range(g):
  hit=False
  for i,j,c in edges:
   if L[j]<L[i]+c:L[j]=L[i]+c;hit=True
  if not hit:break
 else:
  # a final relaxation proves positive cycle
  if any(L[j]<L[i]+c for i,j,c in edges):return None
 req=[{} for _ in range(g)]
 for i,u,j,b in bits:
  w=words[i]+u
  if j<len(w):
   if int(w[-1-j])!=b:return None
  else:
   k=j-len(w);a=req[comp[i]]
   if k in a and a[k]!=b:return None
   a[k]=b
 p=1+(g-1).bit_length()
 need=p+max((max(a,default=-1)+1 for a in req),default=0)
 shift=max(0,need-min(L));L=[x+shift for x in L]
 roots=[]
 for j,l in enumerate(L):
  z=((1<<(p-1))|j)<<(l-p)
  for k,b in req[j].items():z|=b<<k
  assert z.bit_length()==l;roots.append(z)
 return [run(roots[comp[i]],words[i]) for i in range(n)]
def valid(z,eq,neq,ineq,lower,bits):
 t=lambda i,u:run(z[i],u)
 return all(t(i,u)==t(j,v) for i,u,j,v in eq) and all(t(i,u)!=t(j,v) for i,u,j,v in neq) and all(t(j,v).bit_length()>=t(i,u).bit_length()+c for i,u,j,v,c in ineq) and all(t(i,u).bit_length()>=k for i,u,k in lower) and all((t(i,u)>>j&1)==b for i,u,j,b in bits)
def word():return ''.join(R.choice('01') for _ in range(R.randrange(3)))
cases=sat=brchecks=0
for _ in range(160):
 n=2
 E=[(R.randrange(n),word(),R.randrange(n),word()) for j in range(R.randrange(4))]
 N=[(R.randrange(n),word(),R.randrange(n),word()) for j in range(R.randrange(3))]
 I=[(R.randrange(n),word(),R.randrange(n),word(),R.randrange(-2,3)) for j in range(R.randrange(3))]
 L=[(R.randrange(n),word(),R.randrange(1,4)) for j in range(R.randrange(2))]
 B=[(R.randrange(n),word(),R.randrange(3),R.randrange(2)) for j in range(R.randrange(3))]
 z=solve(n,E,N,I,L,B)
 if z is not None:assert valid(z,E,N,I,L,B);sat+=1
 if z is None or max(z)<256:
  expect=any(valid(x,E,N,I,L,B) for x in itertools.product(range(1,256),repeat=n))
  assert expect==(z is not None), (E,N,I,L,B,z)
  brchecks+=1
 cases+=1
# Known genuine constructions with varied append suffixes and across-component length constraints.
for _ in range(240):
 n=5;base=R.randrange(1,32);path=[word()+word() for i in range(n)]
 z=[run(base,w) for w in path];E=[];N=[];I=[];L=[];B=[]
 for i in range(n):
  for j in range(n):
   w=word();u=path[j]+w;v=path[i]+w
   # Appending reverse root suffixes may differ order; retain only actual true equalities.
   if run(z[i],u)==run(z[j],v):E.append((i,u,j,v))
   else:N.append((i,u,j,v))
   c=run(z[j],v).bit_length()-run(z[i],u).bit_length()
   I.append((i,u,j,v,c))
  B.append((i,'',1,z[i]>>1&1))
 out=solve(n,E,N,I,L,B);assert out is not None and valid(out,E,N,I,L,B);cases+=1
assert solve(2,[(0,'1',1,'0')],[],[],[],[]) is None
assert solve(2,[(0,'1',1,''),(1,'0',0,'')],[],[],[],[]) is None
assert solve(2,[(0,'101',1,'')],[(0,'101',1,'')],[],[],[]) is None
print('PI215 constructor fragment controls',cases,'word/length cases',sat,'random SAT',brchecks,'bounded exhaustive comparisons; suffix/cycle/disequality obstructions passed')
