from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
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
def xor_clauses(V,r):
 assert len(set(V))==len(V)<=3
 return [tuple((i,1-b) for i,b in zip(V,bits)) for bits in itertools.product((0,1),repeat=len(V)) if sum(bits)%2!=r]
def bits(k):return list(itertools.product((0,1),repeat=k))
def finder(F,groups,order):
 C=raw.parse(F);assert C is not None
 used=set();E={};consistent=True
 for inds,V,r in groups:
  assert not used.intersection(inds) and len(set(inds))==len(inds)
  assert sorted(C[i] for i in inds)==sorted(xor_clauses(V,r))
  used.update(inds)
  if not add(E,xsum(1<<i for i in V),r):consistent=False
 assert sorted(order)==sorted(set(range(len(C)))-used)
 if not consistent:return None,0,0
 clauses=[tuple(reduce(E,1<<j,b) for j,b in C[i]) for i in order]
 P=[()]
 for c in clauses:P.append(basis(P[-1]+tuple(v for v,r in c)))
 S=[() for _ in P]
 for i in reversed(range(len(clauses))):S[i]=basis(S[i+1]+tuple(v for v,r in clauses[i]))
 I=[intersection(a,b) for a,b in zip(P,S)]
 states={():[]};tests=0
 for i,c in enumerate(clauses):
  nxt={}
  for a,path in states.items():
   for b in bits(len(I[i+1])):
    for l in c:
     if b in nxt:break
     tests+=1
     if solve(list(zip(I[i],a))+list(zip(I[i+1],b))+[l]) is not None:nxt[b]=path+[l]
  states=nxt
 if () not in states:return None,max(map(len,I)),tests
 x=solve(list(E.values())+states[()]);assert x is not None
 a=tuple((x>>i)&1 for i in range(raw.width(C)));assert raw.verify(F,raw.mark(a))
 return a,max(map(len,I)),tests
def form(eq,clauses):
 C=[];G=[]
 for V,r in eq:
  cs=xor_clauses(V,r);G.append((list(range(len(C),len(C)+len(cs))),V,r));C+=cs
 O=list(range(len(C),len(C)+len(clauses)));C+=clauses
 return raw.encode(C),G,O
rng=random.Random(2021);total=tests=sat=0
for _ in range(250):
 n=rng.randrange(1,8)
 eq=[(rng.sample(range(n),rng.randrange(1,min(3,n)+1)),rng.randrange(2)) for i in range(rng.randrange(6))]
 cs=[tuple((j,rng.randrange(2)) for j in rng.sample(range(n),rng.randrange(n+1))) for i in range(rng.randrange(8))]
 F,G,O=form(eq,cs);C=raw.parse(F);a,w,t=finder(F,G,O)
 assert (a is not None)==any(raw.holds(C,b) for b in bits(raw.width(C)))
 total+=1;tests+=t;sat+=a is not None
print('actual raw controls',total,'sat',sat,'transition tests',tests)
for n in (8,24,64):
 eq=[];h=n;eq.append(([0,h],0))
 for j in range(1,n):
  nh=h+1;eq.append(([h,j,nh],0));h=nh
 cs=[];y=h+1
 for j in range(n):
  eq.append(([h,j,y+j],0));cs.append(((j,1),(y+j,1)))
 F,G,O=form(eq,cs);a,w,t=finder(F,G,O);assert a is not None and w<=2
 print('dense parity raw',n,'width',w,'tests',t,'rawbits',len(F))
for n in (64,256):
 F,G,O=form([], [tuple((j,1) for j in range(n))]);a,w,t=finder(F,G,O);assert a is not None and w==0
 print('wide raw clause',n,'width',w,'tests',t)
