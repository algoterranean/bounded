"""Exact paid descriptor for original G2212 affine-permutation raw network."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2209_C2216/Z2211'))
import closure as C
import holonomy_core as H
from closure import Q,raw,mark,frames
from affine import solve

def unary(n):return bytes([1])*n
def word(m,x):return bytes((x>>i)&1 for i in range(m))
def integer(w):return sum(b<<i for i,b in enumerate(w))

def raw_network(m,v,edges):
 return mark(H.encode(m,v,edges).raw())

def descriptor(m,v,edges,w):
 # Explicit unary dimensions/endpoints and full binary matrix rows.
 e=bytearray()
 for i,j,(A,b) in edges:
  e+=unary(i)+b'\x00'+unary(j)+b'\x00'
  for a in A:e+=word(m,a)
  e+=word(m,b)
 _,_,_,eq=H.residual(m,v,edges)
 return Q.frame(unary(m))+Q.frame(unary(v))+Q.frame(e)+Q.frame(word(len(eq),w))

def checked_descriptor(data,N):
 # N pays original raw block/root size. Reject oversized shapes BEFORE
 # constructing the actual raw network and before any large matrix work.
 try:
  f=frames(data)
  if len(f)!=4 or any(x!=1 for x in f[0]+f[1]):return None
  m,v=len(f[0]),len(f[1])
  if m<1 or v<1 or m>N or v>N or m*v>N:return None
  dat=f[2];i=0;edges=[]
  def endpoint():
   nonlocal i
   a=i
   while i<len(dat) and dat[i]==1:i+=1
   if i==len(dat):raise ValueError('missing endpoint delimiter')
   j=i-a;i+=1
   if j>=v:raise ValueError('endpoint outside range')
   return j
  while i<len(dat):
   x=endpoint();y=endpoint()
   if m*(len(edges)+1)>N:return None
   if m*(m+1)>len(dat)-i:return None
   A=tuple(integer(dat[i+m*j:i+m*(j+1)]) for j in range(m));i+=m*m
   b=integer(dat[i:i+m]);i+=m
   P=(A,b)
   # Actual invertibility and exact inverse; not a promise from descriptor.
   inv=H.inverse(P)
   if H.comp(P,inv)!=H.identity(m) or H.comp(inv,P)!=H.identity(m):return None
   edges.append((x,y,P))
  P,T,hol,eq=H.residual(m,v,edges)
  if len(f[3])!=len(eq):return None
  w=integer(f[3])
  if w.bit_count()>m+1 or not H.verify(m,eq,w):return None
  F=raw_network(m,v,edges)
  if len(F)>N:return None
  return m,v,tuple(edges),w,F
 except (ValueError,IndexError,TypeError,StopIteration,AssertionError):return None

def decide_network(m,v,edges):
 # Explicit source graph arithmetic, classical Gaussian solving of this
 # restricted affine problem; not a SAT oracle.
 if m<1 or v<1:raise ValueError('nonpositive width')
 for i,j,(A,b) in edges:
  if not (0<=i<v and 0<=j<v and len(A)==m and all(0<=x<1<<m for x in A) and 0<=b<1<<m):raise ValueError('shape')
  if H.comp((A,b),H.inverse((A,b)))!=H.identity(m):raise ValueError('not invertible')
 P,T,hol,eq=H.residual(m,v,edges)
 F=raw_network(m,v,edges);w=H.contradiction(m,eq)
 if w is not None:
  d=descriptor(m,v,edges,w)
  assert checked_descriptor(d,len(F)) is not None
  return F,None,d
 y=solve(tuple(a for a,b in eq),tuple(b for a,b in eq),m)
 r=integer(y);labels=[H.apply(P[i],r) for i in range(v)]
 assert H.valid_edges(edges,labels)
 w=mark(H.encode(m,v,edges).assignment(H.rawlabels(m,labels)))
 assert Q.val(F,w)
 return F,w,None
