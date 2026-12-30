import sys,itertools,importlib.util
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2009_C2016/D2010'));import sparse_source as S
p=base/'C1505_C1512/A1510/closure2sat.py';s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
N=S.N;P,q,rows=S.compile_source(('start',),S.sparse_step);assert N.parse(P,2)==(q,tuple(rows))
def run(F):
 M=N.Machine(F,2,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);H=[];O=[];R=[]
 while M.s<q:
  H.append((M.h,*M.head));a=N.read_input(F,M.h);w=tuple(x.get(h,0) for x,h in zip(M.tapes,M.head));R.append((M.s,a,*w));z=len(M.out);M.step();O.append(M.out[-1]+1 if len(M.out)>z else 0)
 H.append((M.h,*M.head));return H,O,M,R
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
def exactly(V):return [((i,1),(j,1)) for i,j in itertools.combinations(V,2)]+[tuple((i,0) for i in V)]
def xors(V,r):return [tuple((i,1-b) for i,b in zip(V,z)) for z in itertools.product((0,1),repeat=len(V)) if sum(z)%2!=r]
class Builder:
 def __init__(self):self.C=[];self.n=0;self.cat=[];self.eq=[]
 def var(self):v=self.n;self.n+=1;return v
 def sel(self,vals):
  vals=sorted(set(vals));assert vals
  if len(vals)==1:return {vals[0]:None}
  V=[self.var() for _ in vals];c=exactly(V);i=len(self.C);self.C+=c;self.cat.append((list(range(i,i+len(c))),V));return dict(zip(vals,V))
 def xor(self,V,r):
  c=xors(V,r);i=len(self.C);self.C+=c;self.eq.append((list(range(i,i+len(c))),V,r))
 def require(self,row,d,v):
  if v not in d:raise AssertionError()
  if d[v] is None:return
  self.C.append((() if row is None else ((row,1),))+((d[v],0),))
 def bit(self,row,v,b):self.C.append((() if row is None else ((row,1),))+((v,b),))
def compile_source(F,H,O,unknown,parity,fixed):
 B=Builder();I={i:B.var() for i in unknown};B.xor(list(I.values()),parity)
 Q={0:None};D={};Rmeta=[];nrows=0
 for t,(h,a,b) in enumerate(H[:-1]):
  nxt=H[t+1];U=(1,2) if h-1 in I else (N.read_input(F,h),)
  V=D.get((0,a),{0:None});W=D.get((1,b),{0:None});R=[]
  for s,i,j,k in itertools.product(Q,U,V,W):
   if s>=q:continue
   r=rows[N.scan_index(s,i,(j,k))];x=r.actions
   if (min(len(F)+1,N.move(h,x[2])),N.move(a,x[3]),N.move(b,x[4]))!=nxt:continue
   if (t<len(H)-2 and r.dest>=q) or (t==len(H)-2 and r.dest!=q):continue
   if bool(x[5])!=bool(O[t]) or (fixed and x[5]!=O[t]):continue
   R.append((s,i,j,k))
  if not R:
   B.C.append(());break
  rr=[rows[N.scan_index(s,i,(j,k))] for s,i,j,k in R]
  A=B.sel(range(len(R)));QN=B.sel(r.dest for r in rr);VN=B.sel(r.actions[0] for r in rr);WN=B.sel(r.actions[1] for r in rr)
  for z,(s,i,j,k) in enumerate(R):
   d=A[z];r=rr[z];B.require(d,Q,s);B.require(d,V,j);B.require(d,W,k)
   if h-1 in I:B.bit(d,I[h-1],i-1)
   B.require(d,QN,r.dest);B.require(d,VN,r.actions[0]);B.require(d,WN,r.actions[1])
  Rmeta.append((R,A));Q=QN;D[(0,a)]=VN;D[(1,b)]=WN;nrows+=len(R)
 return B,I,Rmeta,nrows
def hybrid(F,groups,eq):
 C=raw.parse(F);assert C is not None
 used=set();owner={};dom=[];E={}
 for inds,V in groups:
  assert not set(V)&owner.keys() and not set(inds)&used
  assert sorted(C[i] for i in inds)==sorted(exactly(V));used.update(inds)
  for j,v in enumerate(V):owner[v]=(len(dom),j)
  dom.append(len(V))
 for inds,V,r in eq:
  assert not set(V)&owner.keys() and not set(inds)&used
  assert sorted(C[i] for i in inds)==sorted(xors(V,r));used.update(inds)
  if not add(E,xsum(1<<v for v in V),r):return None,0,0,0
 clauses=[]
 for i,c in enumerate(C):
  if i not in used:clauses.append(tuple((1,*owner[v],b) if v in owner else (0,*reduce(E,1<<v,b)) for v,b in c))
 PA=[()];PC=[set()]
 for c in clauses:
  PA.append(basis(PA[-1]+tuple(l[1] for l in c if l[0]==0)));PC.append(PC[-1]|{l[1] for l in c if l[0]==1})
 SA=[() for _ in PA];SC=[set() for _ in PC]
 for i in reversed(range(len(clauses))):
  SA[i]=basis(SA[i+1]+tuple(l[1] for l in clauses[i] if l[0]==0));SC[i]=SC[i+1]|{l[1] for l in clauses[i] if l[0]==1}
 IA=[intersection(a,b) for a,b in zip(PA,SA)];IC=[sorted(a&b) for a,b in zip(PC,SC)]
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
       _,k,z,r=l;ds=[both[k]] if k in both else range(dom[k])
       chosen=next((x for x in ds if int(x!=z)==r),None)
       if chosen is None:continue
       p=path;v=vals|both|{k:chosen}
      nxt[(b,j)]=(p,v);break
  states=nxt
 wa=max(map(len,IA));wc=max(sum((dom[k]-1).bit_length() for k in c) for c in IC)
 if ((),()) not in states:return None,wa,wc,tests
 path,v=states[((),())];x=solve(list(E.values())+path);assert x is not None
 a=tuple(int(v.get(owner[k][0],0)!=owner[k][1]) if k in owner else (x>>k)&1 for k in range(raw.width(C)))
 assert raw.verify(F,raw.mark(a));return a,wa,wc,tests
F=N.encode_formula((((0,0),(0,0)),));H,O,M,orig=run(F);unknown=(5,14)
for parity,fixed in ((1,False),(0,True),(1,True)):
 B,I,Rmeta,nrows=compile_source(F,H,O,unknown,parity,fixed);K=raw.encode(B.C)
 a,wa,wc,t=hybrid(K,B.cat,B.eq)
 assert (a is not None)==(not fixed or parity==0)
 if a is not None:
  G=tuple(a[I[i]] if i in I else b for i,b in enumerate(F));HH,OO,MM,RR=run(G)
  assert HH==H and MM.s==q and (not fixed or OO==O)
  assert all(U[next(j for j,v in A.items() if v is None or a[v]==0)]==r for (U,A),r in zip(Rmeta,RR))
  assert sum(G[i] for i in unknown)%2==parity
 print('native',parity,fixed,'steps',len(H)-1,'rows',nrows,'vars',B.n,'clauses',len(B.C),'rawbits',len(K),'width',wa,wc,'tests',t,'sat',a is not None)
import random
def scan_trace(C):
 F=N.encode_formula(C);M=N.Machine(F,2,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);h=[]
 while M.s<q:
  h.append((M.h,*M.head,tuple(t.get(k,0) for t,k in zip(M.tapes,M.head))));M.step()
 h.append((M.h,*M.head,tuple(t.get(k,0) for t,k in zip(M.tapes,M.head))));return h,M.s,len(M.out)
rng=random.Random(2037);cases=steps=0;mx=0
for _ in range(15):
 sk=[list(rng.randrange(4) for _ in range(rng.randrange(0,4))) for i in range(rng.randrange(0,4))]
 L=sum(map(len,sk));orig=tuple(tuple((v,0) for v in c) for c in sk);a=scan_trace(orig)
 for bits in itertools.product((0,1),repeat=L):
  z=iter(bits);C=tuple(tuple((v,next(z)) for v in c) for c in sk)
  b=scan_trace(C);assert a==b;cases+=1;steps+=len(b[0])-1;mx=max(mx,len(b[0])-1)
print('skeleton variants',cases,'physical steps',steps,'max',mx)
