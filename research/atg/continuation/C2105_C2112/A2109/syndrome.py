import itertools,random,sys,importlib.util
from pathlib import Path
base=Path(__file__).resolve().parents[2]
p=base/'C2097_C2104/A2101/check.py';s=importlib.util.spec_from_file_location('a2101',p);A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
add=A.add;basis=A.basis;rank=A.rank;coeff=A.coeff;intersect=A.intersect;xsum=A.xsum
def structure(C):
 U=[basis(v for v,b in c) for c in C];m=len(U);edges={}
 for i,j in itertools.combinations(range(m),2):edges[i,j]=intersect(U[i],U[j])
 p=list(range(m))
 def find(i):
  while p[i]!=i:i=p[i]
  return i
 T=[];adj=[[] for _ in U]
 for i,j in sorted(edges,key=lambda e:(-len(edges[e]),e)):
  a,b=find(i),find(j)
  if a!=b:
   p[a]=b;E=edges[i,j];T.append((i,j,E));adj[i].append((j,E));adj[j].append((i,E))
 starts=[];rows=[];owner=[]
 for i,X in enumerate(U):starts.append(len(rows));rows.extend(X);owner.extend([i]*len(X))
 B={};N=[]
 for k,v in enumerate(rows):
  ok,t=add(B,v,1<<k)
  if not ok:N.append(t)
 R=[]
 for i,j,E in T:
  for v in E:R.append((coeff(U[i],v)<<starts[i])^(coeff(U[j],v)<<starts[j]))
 D={}
 for x in R:assert add(D,x)[0]
 extra=[]
 for x in N:
  if add(D,x)[0]:extra.append(x)
 local=[[xsum(v for k,v in enumerate(rows) if owner[k]==i and (t>>k)&1) for t in extra] for i in range(m)]
 H=[basis(v for j,E in z for v in E) for z in adj]
 return U,T,adj,starts,rows,R,extra,local,H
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
def fwht(a):
 a=list(a);h=1
 while h<len(a):
  for i in range(0,len(a),2*h):
   for j in range(i,i+h):
    x,y=a[j],a[j+h];a[j]=x+y;a[j+h]=x-y
  h*=2
 return a
def conv(P,Q,N):
 if not P or not Q:return set()
 a=fwht([int(i in P) for i in range(N)]);b=fwht([int(i in Q) for i in range(N)])
 c=fwht([x*y for x,y in zip(a,b)])
 assert all(x>=0 and x%N==0 for x in c)
 return {i for i,x in enumerate(c) if x}
def syndrome_solver(C):
 U,T,adj,starts,rows,R,extra,local,H=structure(C);d=len(extra);N=1<<d
 calls=0
 def recurse(i,p,parentE):
  nonlocal calls
  children=[(j,E,recurse(j,i,E)) for j,E in adj[i] if j!=p]
  table={};plans={}
  for alpha in range(1<<len(H[i])):
   eq=[(v,(alpha>>k)&1) for k,v in enumerate(H[i])]
   def lab(E):return sum(((coeff(H[i],v)&alpha).bit_count()%2)<<k for k,v in enumerate(E))
   loc={}
   for s in range(N):
    eqs=eq+[(v,(s>>k)&1) for k,v in enumerate(local[i])]
    lit=next(((v,b) for v,b in C[i] if solve(eqs+[(v,b)]) is not None),None)
    if lit is not None:loc[s]=lit
   if not loc:continue
   pref=[set(loc)];keys=[]
   for j,E,(ct,cp,cc) in children:
    key=lab(E);keys.append(key);pref.append(conv(pref[-1],set(ct.get(key,{})),N));calls+=1
   if not pref[-1]:continue
   plans[alpha]=(loc,pref,keys)
   t=table.setdefault(lab(parentE),{})
   for s in pref[-1]:t.setdefault(s,alpha)
  return table,plans,children
 root=recurse(0,-1,());table,plans,children=root
 if 0 not in table.get(0,{}):return None,max(map(len,H)),d,calls
 def back(node,i,label,target):
  table,plans,children=node;alpha=table[label][target];loc,pref,keys=plans[alpha]
  result=[]
  for k in reversed(range(len(children))):
   j,E,child=children[k];key=keys[k];poss=child[0][key]
   a=next(x for x in pref[k] if target^x in poss)
   result+=back(child,j,key,target^a);target=a
  result += [(v,(alpha>>k)&1) for k,v in enumerate(H[i])]+[(v,(target>>k)&1) for k,v in enumerate(local[i])]+[loc[target]]
  return result
 x=solve(back(root,0,0,0));assert x is not None
 assert all(any(((x&v).bit_count()&1)==b for v,b in c) for c in C)
 return x,max(map(len,H)),d,calls
def lift(C,n):
 U,T,adj,starts,rows,R,extra,local,H=structure(C);d=len(extra);B={};V=[]
 for t in R+extra:assert add(B,t)[0];V.append(t)
 for j in range(len(rows)):
  t=1<<j
  if add(B,t)[0]:V.append(t)
 assert len(V)==len(rows)
 def theta(x):return (coeff(V,x)>>len(R))&((1<<d)-1)
 CC=[]
 for i,c in enumerate(C):
  CC.append(tuple((v|(theta(coeff(U[i],v)<<starts[i])<<n),b) for v,b in c))
 U2,T2,adj2,starts2,rows2,R2,extra2,local2,H2=structure(CC)
 assert not extra2 and max(map(len,H2))<=max(map(len,H))
 return CC,d
tri=[((1,0),),((2,0),),((3,1),)]
x,h,d,c=syndrome_solver(tri);assert x is None and (h,d)==(0,1)
L,delta=lift(tri,2);assert syndrome_solver(L)[0] is not None
print('defect-only contradiction',h,d,'relaxed lift SAT',True)
C=[((1,0),),((1,1),),((2,0),),((3,0),)]
L,delta=lift(C,2);assert syndrome_solver(L)[0] is None
print('cheap lifted UNSAT',delta,'original clauses',len(C))
for n in (16,64):
 C=[((1<<i,i%2),) for i in range(n)]
 r=sum(i%2 for i in range(n))%2
 for ok in (False,True):
  D=C+[((1<<n)-1,r^int(not ok))];D=D[:-1]+[(D[-1],)]
  x,h,d,c=syndrome_solver(D);assert (x is not None)==ok and d==1 and h==0
  print('dense parity defect',n,'SAT',ok,'h,delta,convolutions',h,d,c)
r=random.Random(2109);cnt=sat=cn=mx=0
for _ in range(80):
 n=r.randrange(1,6);C=[tuple((r.randrange(1<<n),r.randrange(2)) for j in range(r.randrange(0,4))) for i in range(r.randrange(1,7))]
 truth=any(all(any(((x&v).bit_count()&1)==b for v,b in c) for c in C) for x in range(1<<n))
 x,h,d,c=syndrome_solver(C);assert (x is not None)==truth
 L,dl=lift(C,n)
 xl,_,_,_=syndrome_solver(L);assert not truth or xl is not None
 if xl is None:assert not truth
 cnt+=1;sat+=truth;cn+=c;mx=max(mx,d)
print('random syndrome controls',cnt,'SAT',sat,'FWHT calls',cn,'max defect',mx,'lift verified all')
