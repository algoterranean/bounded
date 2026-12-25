import itertools,random
R=random.Random(570)
def conflict(s,t):
 a=dict(s);return any(i in a and a[i]!=v for i,v in t)
def hit(s,a):return all(a[i]==v for i,v in s)
def brute(dom,C,fix={}):
 rows=sorted(set(range(len(dom)))-set(fix))
 for vs in itertools.product(*(range(dom[i]) for i in rows)):
  a=fix|dict(zip(rows,vs))
  if not any(hit(s,a) for s in C):return a
 return None
def simplify(C,fix):
 out=[]
 for s in C:
  if any(i in fix and fix[i]!=v for i,v in s):continue
  t=tuple((i,v) for i,v in s if i not in fix)
  if not t:return None
  out.append(t)
 return out
def components(C):
 seen=set();out=[]
 for i in range(len(C)):
  if i in seen:continue
  todo=[i];seen.add(i);J=[]
  while todo:
   u=todo.pop();J.append(u)
   for v in range(len(C)):
    if v not in seen and conflict(C[u],C[v]):seen.add(v);todo.append(v)
  out.append(J)
 return out
def solve_components(dom,C,fix0={}):
 fx={i:0 for i,d in enumerate(dom) if d==1}|fix0
 C=simplify(C,fx)
 if C is None:return None
 cc=components(C);owners={}
 for j,J in enumerate(cc):
  for z in J:
   for i,v in C[z]:owners.setdefault(i,[]).append((j,v))
 for i,x in owners.items():
  if len({j for j,v in x})>1:
   assert len({v for j,v in x})==1 and dom[i]>=2
   fx[i]=next(a for a in range(dom[i]) if a!=x[0][1])
 for J in cc:
  D=simplify([C[z] for z in J],fx)
  assert D is not None # away-fix can only discard supports
  a=brute(dom,D,fx)
  if a is None:return None
  for s in D:
   for i,v in s:
    if i not in fx:fx[i]=a[i]
  # All fixed private rows of relevant component are included; arbitrary unused ones remain free.
 out={i:fx.get(i,0) for i in range(len(dom))}
 assert not any(hit(s,out) for s in C)
 return out
def separator(dom,C,U):
 choices=[[(i,v) for i,x in C[j] for v in range(dom[i]) if v!=x] for j in U]
 for vals in itertools.product(*choices):
  fx={};ok=True
  for i,a in vals:
   if i in fx and fx[i]!=a:ok=False
   fx[i]=a
  if not ok:continue
  out=solve_components(dom,C,fx)
  if out is not None:return out
 return None
cases=sat=split=sep=0
for _ in range(500):
 dom=[R.randrange(1,4) for i in range(R.randrange(2,7))]
 C=[]
 for j in range(R.randrange(1,9)):
  I=R.sample(range(len(dom)),R.randrange(1,len(dom)+1))
  C.append(tuple(sorted((i,R.randrange(dom[i])) for i in I)))
 exp=brute(dom,C);res=solve_components(dom,C)
 assert (exp is not None)==(res is not None)
 if res is not None:assert not any(hit(s,res) for s in C);sat+=1
 if len(components(C))>1:split+=1
 U=R.sample(range(len(C)),R.randrange(min(3,len(C))+1))
 got=separator(dom,C,U);assert (got is not None)==(exp is not None)
 if got is not None:assert not any(hit(s,got) for s in C)
 cases+=1;sep+=1
# shared row x=1 in two different components: fix x=0, each private contradictory pair disappears
dom=[2,2,2];C=[((0,1),(1,0)),((0,1),(1,1)),((0,1),(2,0)),((0,1),(2,1))]
assert len(components(C))==2
a=solve_components(dom,C);assert a[0]==0 and not any(hit(s,a) for s in C)
print('PI214 conflict-component controls',cases,'full choice cases',sat,'SAT',split,'multi-component',sep,'separator comparisons; shared-away example passed')
