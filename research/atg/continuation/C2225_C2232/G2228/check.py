"""Exact bounded-degree Boolean polynomial-calculus search and actual nonlinear raw controls."""
from pathlib import Path
from itertools import product,combinations
from dataclasses import replace
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2217_C2224/G2220/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('for m in (3,4,8,12,24,48)')[0],env)
Q,N,edge,data,selector,identity,encode,val,rawlabels,yes,packet,mat=map(env.get,('Q','N','edge','data','selector','identity','encode','val','rawlabels','yes','packet','mat'))
p=C/'C2217_C2224/R2217/check.py'
r={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2217)')[0],r)
solve=r['solve'];indicator=r['indicator']
def xor(a,b):return a^b
def mul(A,B):
 out=set()
 for a in A:
  for b in B:
   c=a|b
   if c in out:out.remove(c)
   else:out.add(c)
 return frozenset(out)
def deg(P):return max((a.bit_count() for a in P),default=0)
def ev(P,x):return sum((a&x)==a for a in P)&1
def V(i):return frozenset((1<<i,))
ONE=frozenset((0,));ZERO=frozenset()
def affine(a,b,x,G):
 return frozenset(([0] if (((a&x).bit_count()&1)^b) else [])+[1<<i for i,g in enumerate(G) if (a&g).bit_count()&1])
def table_anf(vals,q,k):
 a=[z>>k&1 for z in vals]
 for i in range(q):
  for b in range(1<<q):
   if b>>i&1:a[b]^=a[b^(1<<i)]
 return [i for i,t in enumerate(a) if t]
def table_poly(vals,inputs,k):
 res=ZERO
 for S in table_anf(vals,len(inputs),k):
  p=ONE
  for j,a in enumerate(inputs):
   if S>>j&1:p=mul(p,a)
  res^=p
 return res
def gauged(m,v,E,statuses=None,s=1,d=0):
 D,P,eq,ctrl=data(m,v,E);chart=solve(D,eq)
 if chart is None:return None
 x,G=chart;polys=[]
 for L,c,o,k,table in ctrl:
  inp=[affine(a,c>>i&1,x,G) for i,a in enumerate(L)]
  for i in range(k):polys.append(affine(1<<(o+i),0,x,G)^table_poly(table,inp,i))
 if statuses is not None:
  ps=[]
  for vertex,a,c in statuses:
   R,b=P[vertex]
   p=0
   for i,z in enumerate(R):
    if a>>i&1:p^=z
   ps.append(affine(p,((a&b).bit_count()&1)^c,x,G))
  polys.append(ONE^frozenset(indicator(ps,s,d)))
 return len(G),polys,chart
# Receipts consist of actual initial equation index, XOR of prior row IDs,
# or multiplication by one variable. Boolean squarefree arithmetic exact.
class Proof:
 def __init__(self,r,eq,D):
  self.r=r;self.eq=eq;self.D=D;self.rows=[];self.ops=[]
 def add(self,op):
  mode,arg=op
  if mode=='input':
   assert 0<=arg<len(self.eq);p=self.eq[arg]
  elif mode=='xor':
   p=ZERO
   for i in arg:assert 0<=i<len(self.rows);p^=self.rows[i]
  elif mode=='mul':
   i,j=arg;assert 0<=i<len(self.rows) and 0<=j<self.r;p=mul(self.rows[i],V(j))
  else:raise ValueError
  assert deg(p)<=self.D
  self.rows.append(p);self.ops.append(op);return len(self.rows)-1
 def check(self):
  q=Proof(self.r,self.eq,self.D)
  for op in self.ops:q.add(op)
  return q.rows==self.rows and bool(q.rows) and q.rows[-1]==ONE
def reduce(basis,P):
 p=P;ids=[]
 while p:
  a=max(p)
  if a not in basis:break
  q,i=basis[a];p^=q;ids.append(i)
 return p,ids
def basis_insert(B,P,idx,proof):
 rem,ids=reduce(B,P)
 if not rem:return False
 if ids:idx=proof.add(('xor',(idx,*ids)))
 assert proof.rows[idx]==rem
 B[max(rem)]=(rem,idx);return True
def high_kernel(images,degree):
 # Compute dependency basis among projected high-degree images; coefficients
 # encode combinations of the ORIGINAL basis vectors, not projected rows.
 B={};kernel=[]
 for i,p in enumerate(images):
  p=frozenset(a for a in p if a.bit_count()>degree);c=1<<i
  while p and max(p) in B:
   q,d=B[max(p)];p^=q;c^=d
  if p:B[max(p)]=(p,c)
  else:kernel.append(c)
 return kernel
def closure(r,eq,D):
 P=Proof(r,eq,D);B={}
 for j,p in enumerate(eq):
  if deg(p)>D:continue
  i=P.add(('input',j));basis_insert(B,p,i,P)
 def done():
  p,ids=reduce(B,ONE)
  if p:return False
  P.add(('xor',tuple(ids)));assert P.check();return True
 if done():return P
 while True:
  n=len(B)
  for j in range(r):
   # freeze basis per variable; all dependencies use these prior nodes
   old=list(B.values())
   images=[mul(p,V(j)) for p,i in old]
   for c in high_kernel(images,D):
    ids=tuple(i for k,(p,i) in enumerate(old) if c>>k&1)
    i=P.add(('xor',ids));z=P.add(('mul',(i,j)))
    basis_insert(B,P.rows[z],z,P)
   if done():return P
  if len(B)==n:return None
# Actual nonlinear permutation chain: coordinates (z,t_0..t_n,p_0..p_{n-1}).
def chain(n,negative):
 m=2*n+2;v=2;E=[edge(0,1,m)]
 # affine chords force t0=0 and tn=1 (or tn=0 in positive variant)
 for i,b in ((1,0),(n+1,int(negative))):
  A=list(identity(m)[0]);A[0]^=1<<i;E.append(edge(1,0,m,A,b))
 for i in range(n):
  # nonlinear shear adds t_{i+1}+t_i*p_i to z, controls unchanged
  A=list(identity(m)[0]);A[0]^=1<<(i+2)
  E.append(edge(1,0,m,A,B=(1,)+(0,)*(m-1),L=(1<<(i+1),1<<(n+2+i)),table=(0,0,0,1)))
 return m,v,E
def explicit_chain(n,negative):
 m,v,E=chain(n,negative);r,eq,(x,G)=gauged(m,v,E)
 symbols=[affine(1<<i,0,x,G) for i in range(m)]
 # first equation after affine boundaries is t1; each next step uses actual
 # free p_i variable. Gaussian basis gives p_i as one free-coordinate bit.
 assert eq[0]==symbols[2]
 P=Proof(r,eq,2);z=P.add(('input',0))
 for i in range(1,n):
  p=symbols[n+2+i]
  assert len(p)==1 and next(iter(p)).bit_count()==1
  k=next(iter(p)).bit_length()-1
  a=P.add(('mul',(z,k)));b=P.add(('input',i));z=P.add(('xor',(a,b)))
  assert P.rows[z]==symbols[i+2]
 assert P.check()==negative
 return r,eq,P
for n in (2,3,4,8,16,32,48):
 m,v,E=chain(n,True);D,P,eq,ctrl=data(m,v,E);h=len(selector(eq,ctrl))
 r,polys,proof=explicit_chain(n,True)
 assert h==2*n-1 and len(proof.ops)==3*n-2
 # Constant linear combinations cannot cancel each unique t_i*p_i term.
 assert all(deg(p)<=2 for p in polys)
 if n<=5:
  assert closure(r,polys,0) is None and closure(r,polys,1) is None
  # Degree-two algorithm searches, and derived receipt independently replayed.
  auto=closure(r,polys,2);assert auto is not None and auto.check()
  print('chain auto',n,'degree2 proof nodes',len(auto.ops),flush=True)
 print('chain',n,'h',h,'D',D,'free vars',r,'explicit degree2 nodes',len(proof.ops),flush=True)
 # Omit any one actual guard; labels can jump from 0 to1 across omitted edge.
 for cut in range(n):
  z=(sum(1<<j for j in range(1+cut+1,n+2))|sum(1<<(n+2+j) for j in range(n)))
  assert val([e for j,e in enumerate(E) if j!=cut+3],(z,z))
  assert not val(E,(z,z))
 # positive boundary variant genuinely consistent
 _,_,P=explicit_chain(n,False)
 assert P.rows[-1]==ZERO
# Independent small exhaustive closure checks at full Boolean degree:
rng=random.Random(2228);tested=0;ref=0
for r0 in (1,2,3,4):
 for _ in range(30):
  eq=[frozenset(i for i in range(1<<r0) if rng.randrange(2)) for j in range(3)]
  truth=any(all(not ev(p,x) for p in eq) for x in range(1<<r0))
  p=closure(r0,eq,r0);assert (p is None)==truth
  if p is not None:assert p.check();ref+=1
  tested+=1
print('full-degree exhaustive small polynomial systems',tested,'refuted',ref,flush=True)
# A necessary cancellation case for the search: individual degree-two
# inputs times x exceed cap, but xor combination cancels high terms.
x,y,z,t=map(V,range(4))
a=mul(y,z)^x;b=mul(y,z)^t
B=[a,b];imgs=[mul(p,x) for p in B]
K=high_kernel(imgs,2)
assert all(deg(p)==3 for p in imgs) and 3 in K and deg(imgs[0]^imgs[1])==2
print('high-degree cancellation kernel control PASS',flush=True)
# Genuine native raw controls with small n. Check all tree-compatible roots
# plus deterministic incompatible samples; actual graph verifier not surrogate.
E0,parsed=yes();checks=0;full=0;reuse=0;maxraw=0
for negative in (False,True):
 n=2;m,v,E=chain(n,negative);c=encode(m,v,E);F=c.raw();maxraw=max(maxraw,len(F));r=None
 for j in range(1<<m):
  for lab in ((j,j),(j,j^1)):
   w=c.assignment(rawlabels(m,lab));ok=N.raw_verify(F,w);assert ok==val(E,lab);checks+=1
   if ok:
    if r is None:r=packet(E0,parsed,F,w);full+=1
    else:
     rr=replace(r,assignment=Q.mark(w));assert rr.trace is r.trace and rr.clock is r.clock and N.raw_verify(F,Q.unmark(rr.assignment));reuse+=1
 print('actual chain negative',negative,'checks so far',checks,flush=True)
print('actual raw controls',checks,'full Q',full,'same-record substitutions',reuse,'max raw bits',maxraw)
# Positive graph plus a separately feasible global status count can be
# refuted by degree-two calculus, not just by the graph's guards alone.
for n in (3,4):
 m,v,E=chain(n,False)
 sts=[(0,1<<n,0),(0,1<<(n-1),0)]
 r0,eq0,_=gauged(m,v,E)
 assert closure(r0,eq0,2) is None
 r0,eq0,_=gauged(m,v,E,sts,2,2)
 proof=closure(r0,eq0,2);assert proof is not None and proof.check()
 print('joint nonlinear+weight2 degree2 refutation',n,'nodes',len(proof.ops),flush=True)
# Actual mixed count of G1441 on the underlying raw vertex tuple.
mc=0;mq=0;mr=0
for negative in (False,True):
 m,v,E=chain(2,negative);c=encode(m,v,E,True);F=c.raw();r=None
 for x in range(16):
  lab=(x,x)
  cnt=0
  for k in range(8):
   a=c.assignment(rawlabels(m,lab)+env['bits'](3,k)+env['bits'](3,0))
   ok=N.raw_verify(F,a);cnt+=ok;mc+=1
   if ok:
    if r is None:r=packet(E0,parsed,F,a);mq+=1
    else:
     rr=replace(r,assignment=Q.mark(a));assert rr.trace is r.trace and rr.clock is r.clock and N.raw_verify(F,Q.unmark(rr.assignment));mr+=1
  assert cnt==2+2*val(E,lab)
print('actual mixed count raw checks',mc,'full Q',mq,'same-trace substitutions',mr,flush=True)
def weight2_raw(n):
 m,v,E=chain(n,False);c=encode(m,v,E)
 # count two actual status bits t_(n-1),t_(n-2) in root:
 a,b=n,n-1
 lo=c.gate((a,b),lambda x,y:x^y);hi=c.gate((a,b),lambda x,y:x&y)
 c.C.extend((((lo,0),),((hi,1),)))
 return m,v,E,c
m,v,E,c=weight2_raw(3);F=c.raw();wchecks=0
for x in range(1<<m):
 lab=(x,x);a=c.assignment(rawlabels(m,lab));ok=N.raw_verify(F,a)
 assert ok==(val(E,lab) and bool((x>>3)&1) and bool((x>>2)&1))==False
 wchecks+=1
print('actual graph+weight contradiction raw tests',wchecks,flush=True)
# Standard sound prefix receipt for generated graph+optional weighted block.
def prefix_receipt(F,n,ops,degree=2,weighted=False):
 if weighted:
  m,v,E,c=weight2_raw(n);sts=[(0,1<<n,0),(0,1<<(n-1),0)]
  r,eq,_=gauged(m,v,E,sts,2,2)
 else:
  m,v,E=chain(n,True);c=encode(m,v,E);r,eq,_=gauged(m,v,E)
 B=c.raw()
 if tuple(F[:len(B)])!=B:return False
 try:
  p=Proof(r,eq,degree)
  for op in ops:p.add(op)
  return bool(p.rows) and p.rows[-1]==ONE
 except (AssertionError,ValueError,IndexError,TypeError):return False
rc=0
for weighted in (False,True):
 n=3
 if weighted:
  m,v,E,c=weight2_raw(n);r,eq,_=gauged(m,v,E,[(0,1<<n,0),(0,1<<(n-1),0)],2,2);P=closure(r,eq,2)
 else:
  m,v,E=chain(n,True);c=encode(m,v,E);r,eq,P=explicit_chain(n,True)
 F=c.raw()+N.encode_formula((((200,1),),))
 assert prefix_receipt(F,n,P.ops,weighted=weighted)
 assert not prefix_receipt(F[3:],n,P.ops,weighted=weighted)
 assert not prefix_receipt(F,n,P.ops[:-1],weighted=weighted)
 assert not prefix_receipt(F,n,P.ops+[('mul',(len(P.ops),0))],weighted=weighted)
 rc+=4
print('actual prefix receipt and mutation guards',rc,flush=True)
