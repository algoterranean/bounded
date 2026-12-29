import random,itertools,sys,importlib.util
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2097_C2104/A2101/check.py';s=importlib.util.spec_from_file_location('a',p);A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def local_opt(U):
 U=list(map(A.basis,U));m=len(U);edge={(i,j):A.intersect(U[i],U[j]) for i,j in itertools.combinations(range(m),2)}
 p=list(range(m));adj=[[] for _ in U]
 def f(i):
  while p[i]!=i:i=p[i]
  return i
 for i,j in sorted(edge,key=lambda e:(-len(edge[e]),e)):
  a,b=f(i),f(j)
  if a!=b:p[a]=b;adj[i].append(j);adj[j].append(i)
 def cut(S):
  a=tuple(v for i,V in enumerate(U) if i in S for v in V);b=tuple(v for i,V in enumerate(U) if i not in S for v in V)
  return A.rank(a)+A.rank(b)-A.rank(a+b)
 def comp(j,i):
  S={j}
  for k in adj[j]:
   if k!=i:S|=comp(k,j)
  return S
 graph={};nextid=m;ports={};bestw=0
 def connect(a,b):
  graph.setdefault(a,set()).add(b);graph.setdefault(b,set()).add(a)
 for i in range(m):
  nbr=sorted(adj[i]);D=len(nbr)
  if not D:continue
  groups=[comp(j,i) for j in nbr];cost={0:0};best={0:0};choice={}
  for mask in range(1,1<<D):
   S=set().union(*(groups[k] for k in range(D) if (mask>>k)&1));cost[mask]=cut(S)
   if mask.bit_count()==1:best[mask]=cost[mask];continue
   a=(mask-1)&mask;opts=[];lo=mask&-mask
   while a:
    b=mask^a
    if b and a&lo:opts.append((max(cost[mask],best[a],best[b]),a,b))
    a=(a-1)&mask
   best[mask],a,b=min(opts);choice[mask]=(a,b)
  full=(1<<D)-1;bestw=max(bestw,best[full])
  def node(mask):
   nonlocal nextid
   k=nextid;nextid+=1
   if mask.bit_count()==1:ports[i,nbr[mask.bit_length()-1]]=k;return k
   a,b=choice[mask];connect(k,node(a));connect(k,node(b));return k
  connect(i,node(full))
 for i in range(m):
  for j in adj[i]:
   if i<j:connect(ports[i,j],ports[j,i])
 for k in list(graph):
  if k>=m and len(graph[k])==2:
   a,b=graph.pop(k);graph[a].remove(k);graph[b].remove(k);connect(a,b)
 seen=[]
 def scan(i,p):
  S={i} if i<m else set()
  for j in graph[i]:
   if j!=p:S|=scan(j,i)
  seen.append(cut(S));return S
 assert scan(0,-1)==set(range(m))
 assert max(seen)==bestw
 return bestw
rng=random.Random(2110);improve=0
for _ in range(300):
 n=rng.randrange(3,9);m=rng.randrange(4,9);U=[tuple(rng.randrange(1<<n) for _ in range(rng.randrange(1,4))) for i in range(m)]
 d,h,w,o,c,g=A.generate(U);l=local_opt(U);assert o<=l<=w
 if l<w:
  improve+=1
  if improve==1:print('strict example',U,'delta,h,greedy,opt,local',d,h,w,o,l)
print('local optimization tested',300,'strict improvements',improve)
