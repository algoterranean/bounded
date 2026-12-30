"""G2212 exact affine-permutation topology and actual raw/Q diagnostics."""
from pathlib import Path
from itertools import product
from dataclasses import replace
import random,sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# matrix rows binary word; affine pair (rows, constant word)
def parity(x):return x.bit_count()&1
def mat(A,x):return sum(parity(a&x)<<i for i,a in enumerate(A))
def linear(A,B):return tuple(reduce_xor(B[j] for j in range(len(B)) if a>>j&1) for a in A)
def reduce_xor(it):
 z=0
 for x in it:z^=x
 return z
def identity(m):return tuple(1<<j for j in range(m)),0
def apply(P,x):return mat(P[0],x)^P[1]
def comp(P,Q):return linear(P[0],Q[0]),mat(P[0],Q[1])^P[1]
def inverse(P):
 A,b=P;m=len(A);rows=[a|1<<(m+i) for i,a in enumerate(A)]
 for j in range(m):
  i=next(i for i in range(j,m) if rows[i]>>j&1);rows[j],rows[i]=rows[i],rows[j]
  for i in range(m):
   if i!=j and rows[i]>>j&1:rows[i]^=rows[j]
 B=tuple(a>>m for a in rows);return B,mat(B,b)
def tree(m,v,edges):
 P={0:identity(m)};treeids=[]
 while len(P)<v:
  for k,(i,j,H) in enumerate(edges):
   if i in P and j not in P:P[j]=comp(H,P[i]);treeids.append(k);break
   if j in P and i not in P:P[i]=comp(inverse(H),P[j]);treeids.append(k);break
  else:raise ValueError('disconnected')
 return P,treeids
def residual(m,v,edges):
 P,T=tree(m,v,edges)
 hol=[]
 for k,(i,j,H) in enumerate(edges):
  if k not in T:hol.append(comp(inverse(P[j]),comp(H,P[i])))
 eq=[]
 for H in hol:
  A,b=H
  for i,a in enumerate(A):eq.append((a^(1<<i),(b>>i)&1))
 return P,T,hol,eq
def contradiction(m,eq):
 # independent basis rows carry bit mask of original row identities
 basis={}
 for i,(a,b) in enumerate(eq):
  x,y,w=a,b,1<<i
  while x:
   j=x.bit_length()-1
   if j not in basis:basis[j]=(x,y,w);break
   z,c,v=basis[j];x^=z;y^=c;w^=v
  else:
   if y:return w
 return None
def verify(m,eq,w):
 return w is not None and w>0 and w.bit_length()<=len(eq) and reduce_xor(a for i,(a,b) in enumerate(eq) if w>>i&1)==0 and reduce_xor(b for i,(a,b) in enumerate(eq) if w>>i&1)==1
def valid_edges(edges,labels):return all(apply(H,labels[i])==labels[j] for i,j,H in edges)
def roots(m,hol):return [x for x in range(1<<m) if all(apply(H,x)==x for H in hol)]
def figure(m,conflict):
 I=identity(m);A=list(I[0]);A[0]^=2
 H=(tuple(A),0);K=(tuple(A),int(conflict))
 return [(0,1,I),(1,2,I),(0,3,I),(3,4,I),(2,0,H),(4,0,K)]
def rand_aff(m,rng):
 A=list(identity(m)[0])
 for _ in range(2*m):
  if m>1:
   i,j=rng.sample(range(m),2);A[i]^=A[j]
 return tuple(A),rng.randrange(1<<m)
class Circuit:
 def __init__(self,n):self.n=n;self.g=[];self.C=[((i,0),(i,1)) for i in range(n)]
 def gate(self,ins,fn):
  o=self.n+len(self.g);self.g.append((ins,fn))
  for t in product((0,1),repeat=len(ins)):
   self.C.append(tuple((v,1-b) for v,b in zip(ins,t))+((o,int(fn(*t))),))
  return o
 def assignment(self,w):
  w=list(w)
  for ins,fn in self.g:w.append(int(fn(*(w[v] for v in ins))))
  return tuple(w)
 def raw(self):return N.encode_formula(tuple(self.C))
def encode(m,v,edges,mixed=False):
 # Direct edge equations each with unique acyclic XOR gate extensions.
 # Mixed version evaluates all edge tests, then accepts the G1441 B_t relation.
 c=Circuit(m*v+(6 if mixed else 0));tests=[]
 for i,j,(A,b) in edges:
  for k,a in enumerate(A):
   ins=[i*m+t for t in range(m) if a>>t&1]
   assert ins
   z=ins[0]
   for w in ins[1:]:z=c.gate((z,w),lambda a,b:a^b)
   t=c.gate((z,j*m+k),lambda a,d,b=(b>>k)&1:(a^d)==b)
   tests.append(t)
 if not mixed:
  c.C.extend(((t,1),) for t in tests)
 else:
  t=tests[0]
  for w in tests[1:]:t=c.gate((t,w),lambda a,b:a and b)
  inp=(t,)+tuple(range(m*v,m*v+6))
  def rel(t,*bits):
   a=sum(b<<i for i,b in enumerate(bits[:3]));d=sum(b<<i for i,b in enumerate(bits[3:]))
   return a<5 and d<5 and (a!=d if t or (a<3 and d<3) else a==d and a>=3)
  out=c.gate(inp,rel);c.C.append(((out,1),))
 return c
def bits(m,x):return tuple((x>>j)&1 for j in range(m))
def rawlabels(m,z):return sum((bits(m,x) for x in z),())
def yes():
 q=1;rows=[N.Row(q,tuple(w)+(1,)+(1,)*5) for a in range(4) for w in product(range(3),repeat=5)]
 E=N.serialize(rows,q,5);return E,N.parse(E,5)
def packet(E,parsed,F,w):
 q,rows=parsed;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
 h=[Q.snap(M)];M.step();h.append(Q.snap(M));r=Q.build(E,F,h,1,w)
 assert Q.check_q(E,Q.mark(F),Q.mark((1,)),bytearray(),r,parsed)
 return r
