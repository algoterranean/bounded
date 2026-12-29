from pathlib import Path
import importlib.util,sys,itertools
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
def basis(vs):
 d={}
 for v in vs:
  while v:
   k=v.bit_length()-1
   if k not in d:d[k]=v;break
   v^=d[k]
 return list(d.values())
def forms(W,n):
 A=basis(x^W[0] for x in W)
 return [sum(((x>>i)&1)<<j for j,x in enumerate(A)) for i in range(n)]
def sat(F):
 C=raw.parse(F);n=raw.width(C)
 return [x for x in range(1<<n) if raw.verify(F,raw.mark(tuple((x>>j)&1 for j in range(n))))]
def clique(m,offset=0):
 E=[((offset+i,1),(offset+j,1)) for i,j in itertools.combinations(range(m),2)]
 return E+[tuple((offset+i,0) for i in range(m))]
def cut(V,W):
 return len(basis(V))+len(basis(W))-len(basis(V+W))
def checkpart(C,coord,core,tail,m):
 E=len(core);counter=0;minrank=m
 for mask in range(1<<E):
  if not (E<=3*mask.bit_count()<=2*E):continue
  L=[core[j] for j in range(E) if (mask>>j)&1];R=[core[j] for j in range(E) if not ((mask>>j)&1)]
  X={i for j in L for i,b in C[j]};Y={i for j in R for i,b in C[j]}
  assert X<=Y or Y<=X
  B=X&Y;assert 2*len(B)>=m-1
  for side in (0,1):
   a=L+(tail if side==0 else []);b=R+(tail if side==1 else [])
   v=[coord[i] for j in a for i,_ in C[j]];w=[coord[i] for j in b for i,_ in C[j]]
   r=cut(v,w);assert r>=len(B)-1
   minrank=min(minrank,r);counter+=1
 return counter,minrank
for m in range(3,7):
 C=clique(m);F=raw.encode(C);C=raw.parse(F);W=sat(F)
 assert len(W)==m and len(basis(x^W[0] for x in W))==m-1
 assert all({b for c in C for j,b in c if j==i}=={0,1} for i in range(m))
 for j in range(len(C)):
  D=C[:j]+C[j+1:];assert len(sat(raw.encode(D)))>m
 ctr,r=checkpart(C,forms(W,m),list(range(len(C)-1)),[len(C)-1],m)
 print('exact-one raw',m,'witnesses',len(W),'balanced cuts',ctr,'minimum semantic rank',r,'rawbits',len(F))
for m in (4,5,6):
 base=[((0,1),(1,0)),((0,0),(1,1))];n=2;C=base+clique(m,n)+[((0,1),(n,1))]
 F=raw.encode(C);W=sat(F);B=sat(raw.encode(base));coord=forms(W,n+m)
 for b in B:
  for j in range(1,m):assert (b|(((1<<m)-1-(1<<j))<<n)) in W
 assert {x&((1<<n)-1) for x in W}==set(B)
 core=[k for k,c in enumerate(C) if len(c)==2 and all(i>=n+1 and b==1 for i,b in c)]
 tail=[k for k in range(len(C)) if k not in core]
 ctr,r=checkpart(C,coord,core,tail,m-1)
 print('connected lift',m,'source witnesses',len(B),'total witnesses',len(W),'balanced cuts',ctr,'minimum semantic rank',r)
import random
def block_clauses(V):
 return [((i,1),(j,1)) for i,j in itertools.combinations(V,2)]+[tuple((i,0) for i in V)]
def compile_cats(F,groups):
 C=raw.parse(F);n=raw.width(C);used=set();owner={};dom=[];isCat=[]
 for inds,V in groups:
  assert len(V)>=2 and len(set(V))==len(V) and not set(V)&owner.keys()
  assert not set(inds)&used and len(set(inds))==len(inds)
  assert sorted(C[i] for i in inds)==sorted(block_clauses(V))
  used.update(inds);k=len(dom);dom.append(len(V));isCat.append(True)
  for j,v in enumerate(V):owner[v]=(k,j)
 for v in range(n):
  if v not in owner:owner[v]=(len(dom),0);dom.append(2);isCat.append(False)
 clauses=[tuple((*owner[v],b) for v,b in c) for i,c in enumerate(C) if i not in used]
 P=[set()]
 for c in clauses:P.append(P[-1]|{k for k,j,b in c})
 S=[set() for _ in P]
 for i in reversed(range(len(clauses))):S[i]=S[i+1]|{k for k,j,b in clauses[i]}
 I=[sorted(x&y) for x,y in zip(P,S)]
 def value(k,j,q):return int(q!=j) if isCat[k] else q
 states={():{}};tests=0
 for i,c in enumerate(clauses):
  nxt={}
  for a,path in states.items():
   aa=dict(zip(I[i],a))
   for bv in itertools.product(*(range(dom[k]) for k in I[i+1])):
    if bv in nxt:continue
    bb=dict(zip(I[i+1],bv))
    if any(aa[k]!=bb[k] for k in aa.keys()&bb.keys()):continue
    cc=aa|bb
    for k,j,b in c:
     tests+=1
     opts=[cc[k]] if k in cc else range(dom[k])
     val=next((q for q in opts if value(k,j,q)==b),None)
     if val is None:continue
     assert all(path.get(k2,q)==q for k2,q in cc.items()) and path.get(k,val)==val
     nxt[bv]=path|cc|{k:val};break
  states=nxt
 if () not in states:return None,tests
 a=tuple(value(k,j,states[()].get(k,0)) for k,j in (owner[v] for v in range(n)))
 assert raw.verify(F,raw.mark(a))
 return a,tests
rng=random.Random(2029);trials=tests=nsat=0
for _ in range(150):
 m=rng.randrange(2,5);n=m+2;V=list(range(m));C=block_clauses(V);G=[(list(range(len(C))),V)]
 for j in range(rng.randrange(8)):
  C.append(tuple((i,rng.randrange(2)) for i in rng.sample(range(n),rng.randrange(n+1))))
 F=raw.encode(C);a,t=compile_cats(F,G);cs=raw.parse(F)
 assert (a is not None)==any(raw.holds(cs,w) for w in itertools.product((0,1),repeat=raw.width(cs)))
 trials+=1;tests+=t;nsat+=a is not None
print('categorical raw',trials,'sat',nsat,'transition tests',tests)
for m in (8,24,64):
 V=list(range(m));C=block_clauses(V);G=[(list(range(len(C))),V)]
 C.extend([((m,1),(0,1)),((m,0),(1,1)),((2,0),(m,1))])
 F=raw.encode(C);a,t=compile_cats(F,G);assert a is not None
 print('categorical connected',m,'rawbits',len(F),'tests',t)
