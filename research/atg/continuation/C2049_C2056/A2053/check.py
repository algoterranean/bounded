import sys,itertools,importlib.util,random
from pathlib import Path
base=Path(__file__).resolve().parents[2];sys.path.insert(0,str(base/'C2017_C2024/D2018'));import transport as T
p=base/'C1505_C1512/A1510/closure2sat.py';s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
N=T.N
def decode(K):
 D=raw.parse(K)
 if D is None:return None
 n=raw.width(D)
 if n%2:return None
 L=n//2
 if len(D)<L:return None
 C0=D[:-L] if L else D;tail=D[-L:] if L else ()
 succ=[]
 for i,c in enumerate(tail):
  if len(c)!=2 or c[0]!=(i,0) or c[1][1]!=1 or not 0<=c[1][0]<L:return None
  succ.append(c[1][0])
 if len(set(succ))!=L:return None
 labels={}
 for i in range(L):
  if i in labels:continue
  j=i
  while j not in labels:labels[j]=i;j=succ[j]
  if j!=i:return None
 dense={v:i for i,v in enumerate(sorted(set(labels.values())))}
 C=[];i=k=0
 while k<len(C0):
  c=C0[k]
  if not c:C.append(());k+=1;continue
  clause=[]
  while True:
   if i>=L or k>=len(C0):return None
   c=C0[k];prefix=() if not clause else ((L+i-1,0),)
   if len(c)!=len(prefix)+2 or c[:len(prefix)]!=prefix or c[-2][0]!=i or c[-1]!=(L+i,1):return None
   clause.append((dense[labels[i]],c[-2][1]));i+=1;k+=1
   if k<len(C0) and C0[k]==((L+i-1,0),):k+=1;break
  C.append(tuple(clause))
 if i!=L:return None
 C=tuple(C)
 return C if raw.encode(T.spec(C)[0])==K else None
def add(B,v,r=0):
 while v:
  k=v.bit_length()-1
  if k not in B:B[k]=(v,r);return True
  w,t=B[k];v^=w;r^=t
 return not r
def basis(V):
 B={}
 for v in V:add(B,v)
 return tuple(v for v,r in B.values())
def xsum(V):
 r=0
 for v in V:r^=v
 return r
def intersection(A,B):
 D={}
 for i,v in enumerate(A):add(D,v,1<<i)
 out=[]
 for v in B:
  r=0
  while v:
   k=v.bit_length()-1
   if k not in D:D[k]=(v,r);break
   w,t=D[k];v^=w;r^=t
  if not v and r:out.append(xsum(A[i] for i in range(len(A)) if (r>>i)&1))
 return basis(out)
def solve(E):
 B={}
 for v,r in E:
  if not add(B,v,r):return None
 x=0
 for k,(v,r) in sorted(B.items()):
  if ((v&x).bit_count()&1)!=r:x|=1<<k
 return x
def reduce(E,v,r):
 for k,(w,t) in sorted(E.items(),reverse=True):
  if (v>>k)&1:v^=w;r^=t
 return v,r
def recognize(C):
 pool={}
 for i,c in enumerate(C):pool.setdefault(tuple(sorted(c)),[]).append(i)
 used=set();owner={};dom=[];E={}
 def take(cs):
  out=[]
  for c in cs:
   j=next((i for i in pool.get(tuple(sorted(c)),()) if i not in used and i not in out),None)
   if j is None:return None
   out.append(j)
  return out
 for c in C:
  V=sorted(i for i,b in c)
  if len(V)<2 or len(set(V))!=len(V) or set(V)&owner.keys() or len({b for _,b in c})!=1:continue
  b=c[0][1];req=[tuple((i,1-b) for i in ij) for ij in itertools.combinations(V,2)]+[tuple((i,b) for i in V)]
  inds=take(req)
  if inds is None:continue
  used.update(inds)
  for j,v in enumerate(V):owner[v]=(len(dom),j,b)
  dom.append(len(V))
 for c in C:
  V=sorted(i for i,b in c)
  if not 1<=len(V)<=3 or len(set(V))!=len(V) or set(V)&owner.keys():continue
  for r in (0,1):
   req=[tuple((i,1-b) for i,b in zip(V,z)) for z in itertools.product((0,1),repeat=len(V)) if sum(z)%2!=r]
   inds=take(req)
   if inds is None:continue
   used.update(inds)
   if not add(E,xsum(1<<v for v in V),r):return None
 return used,owner,dom,E
def finder(C,cap):
 r=recognize(C)
 if r is None:return 'unsat',None,0,0
 used,owner,dom,E=r;clauses=[]
 for i,c in enumerate(C):
  if i not in used:clauses.append(tuple((1,*owner[v],b) if v in owner else (0,*reduce(E,1<<v,b)) for v,b in c))
 PA=[()];PC=[set()]
 for c in clauses:
  PA.append(basis(PA[-1]+tuple(l[1] for l in c if l[0]==0)));PC.append(PC[-1]|{l[1] for l in c if l[0]==1})
 SA=[() for _ in PA];SC=[set() for _ in PC]
 for i in reversed(range(len(clauses))):
  SA[i]=basis(SA[i+1]+tuple(l[1] for l in clauses[i] if l[0]==0))
  SC[i]=SC[i+1]|{l[1] for l in clauses[i] if l[0]==1}
 IA=[intersection(a,b) for a,b in zip(PA,SA)];IC=[sorted(a&b) for a,b in zip(PC,SC)]
 w=max(len(a)+sum((dom[k]-1).bit_length() for k in c) for a,c in zip(IA,IC))
 if w>cap:return 'reject',None,w,0
 states={((),()):([],{})};tests=0
 for i,c in enumerate(clauses):
  nxt={}
  for (a,k),(path,vals) in states.items():
   old=dict(zip(IC[i],k))
   for b in itertools.product((0,1),repeat=len(IA[i+1])):
    Q=list(zip(IA[i],a))+list(zip(IA[i+1],b))
    if solve(Q) is None:continue
    for j in itertools.product(*(range(dom[k]) for k in IC[i+1])):
     if (b,j) in nxt:continue
     new=dict(zip(IC[i+1],j))
     if any(old[k]!=new[k] for k in old.keys()&new.keys()):continue
     both=old|new
     for l in c:
      tests+=1
      if l[0]==0:
       if solve(Q+[(l[1],l[2])]) is None:continue
       p=path+[(l[1],l[2])];v=vals|both
      else:
       _,k,z,minor,r=l;ds=[both[k]] if k in both else range(dom[k])
       chosen=next((x for x in ds if (minor if x==z else 1-minor)==r),None)
       if chosen is None:continue
       p=path;v=vals|both|{k:chosen}
      nxt[(b,j)]=(p,v);break
  states=nxt
 if ((),()) not in states:return 'unsat',None,w,tests
 path,v=states[((),())];x=solve(list(E.values())+path);assert x is not None
 def bit(i):
  if i not in owner:return (x>>i)&1
  k,j,b=owner[i];return b if v.get(k,0)==j else 1-b
 a=tuple(bit(i) for i in range(raw.width(C)));assert raw.holds(C,a)
 return 'sat',a,w,tests
def section(K,cap):
 C=decode(K)
 if C is None:return 'invalid',None,0,0
 status,a,w,t=finder(C,cap)
 if a is None:return status,None,w,t
 z=T.forward(C,a);assert raw.verify(K,raw.mark(z))
 return status,z,w,t
rng=random.Random(2053);S,q,rr=T.compile_source(('guard_start',),T.guard_step)
cnt=sat=steps=tests=0
for _ in range(24):
 C=tuple(tuple((rng.randrange(5),rng.randrange(2)) for j in range(rng.randrange(0,3))) for i in range(rng.randrange(0,4)))
 F=N.encode_formula(C);K,h,ok=T.src_run(S,F);assert ok;K=raw.mark(K)
 dec=decode(K);assert dec is not None
 status,z,w,t=section(K,10)
 truth=any(N.raw_verify(F,a) for a in itertools.product((0,1),repeat=raw.width(C)))
 assert (status=='sat')==truth
 if z is not None:assert N.raw_verify(F,T.backward(C,z));sat+=1
 cnt+=1;steps+=len(h)-1;tests+=t
print('physical sections',cnt,'sat',sat,'steps',steps,'DP tests',tests)
for n in (4,8):
 C=[((i,1),(j,1)) for i,j in itertools.combinations(range(n),2)]
 K=raw.encode(T.spec(C)[0]);st,z,w,t=section(K,2);assert st=='reject'
 C=tuple(C+[tuple((i,0) for i in range(n))]);K=raw.encode(T.spec(C)[0]);s,z,v,t=section(K,2);assert s=='sat' and v==0
 print('categorical cap',n,'bare rank',w,'exact-one width',v,'witnessbits',len(z))
C=(((0,1),(1,0)),((0,0),(1,1)),((2,1),(3,1)),((2,1),(4,1)),((3,1),(4,1)),((2,0),(3,0),(4,0)),((0,1),(2,0)),((1,0),(4,0)))
K=raw.encode(T.spec(C)[0]);st,z,w,t=section(K,3);assert st=='sat' and raw.verify(K,raw.mark(z));print('coupled',w,t,len(z))
D=list(raw.parse(K));D[-1]=((0,0),(0,1));assert decode(raw.encode(D)) is None
print('corrupt cycle rejected')
