import random,itertools
R=random.Random(594)
def append(x,u):return (x<<len(u))|int(u or '0',2)
def valid(z,E):return all(append(z[i],u)!=append(z[j],v) for i,u,j,v in E)
def trim(A,E):
 d=[0]*len(A)
 for i,u,j,v in E:d[i]+=1;d[j]+=1
 return [x[:d[i]+1] for i,x in enumerate(A)]
def recolor(z,B,E):
 z=list(z)
 for i in range(len(B)):
  if z[i] not in B[i]:
   x=next(v for v in B[i] if valid(z[:i]+[v]+z[i+1:],E))
   z[i]=x
 return z
def forest(B,E):
 n=len(B);adj=[set() for _ in B]
 for i,u,j,v in E:adj[i].add(j);adj[j].add(i)
 def edge(i,x,j,y):
  return all(append(x,u)!=append(y,v) if a==i else append(y,u)!=append(x,v) for a,u,b,v in E if {a,b}=={i,j})
 seen=set()
 def go(i,p):
  seen.add(i);children=[]
  for j in adj[i]-{p}:
   assert j not in seen
   children.append((j,go(j,i)))
  return [x for x in B[i] if all(any(edge(i,x,j,y) for y in D) for j,D in children)]
 return all(bool(go(i,-1)) for i in range(n) if i not in seen)
def word():return ''.join(R.choice('01') for _ in range(R.randrange(3)))
cases=sat=forests=changed=0
for k in range(500):
 n=R.randrange(1,6);L=[R.randrange(1,5) for _ in range(n)]
 A=[]
 for l in L:
  M={j:R.randrange(2) for j in range(l-1) if R.random()<.3}
  A.append([v for v in range(1<<(l-1),1<<l) if all(v>>j&1==b for j,b in M.items())])
 E=[]
 if k%2:
  links=[(i,R.randrange(i)) for i in range(1,n) if R.random()<.8]
 else:links=[(i,j) for i,j in itertools.combinations(range(n),2) if R.random()<.5]
 for i,j in links:
  for _ in range(R.randrange(1,4)):E.append((i,word(),j,word()))
 B=trim(A,E);assert sum(map(len,B))<=n+2*len(E)
 x=next((z for z in itertools.product(*A) if valid(z,E)),None)
 y=next((z for z in itertools.product(*B) if valid(z,E)),None)
 assert (x is None)==(y is None)
 if x is not None:
  # Test a last solution to exercise nontrivial replacements.
  z=next(z for z in itertools.product(*(a[::-1] for a in A)) if valid(z,E))
  v=recolor(z,B,E);assert valid(v,E) and all(q in b for q,b in zip(v,B))
  changed+=sum(a!=b for a,b in zip(z,v));sat+=1
 if k%2:assert forest(B,E)==(x is not None);forests+=1
 cases+=1
print('PI217 exact local trimming controls',cases,'cases',sat,'SAT',forests,'forest messages',changed,'actual recolorings')
