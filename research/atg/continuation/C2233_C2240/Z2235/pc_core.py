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
