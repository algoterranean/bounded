"""Paid G2220 explicit nonlinear selector negative leaf."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2217_C2224/Z2219'))
import holonomy as H
import nonlinear_core as G
from closure import Q,raw,mark,frames
from affine import solve
from holonomy import unary,word,integer

def raw_network(m,v,edges):return mark(G.encode(m,v,edges).raw())

def descriptor(m,v,edges,chosen,sel,certs):
 data=[];D,P,eq,ctrl=G.data(m,v,edges)
 for i,j,A,b,B,L,tab in edges:
  k=G.dims((i,j,A,b,B,L,tab));q=len(L)
  data.append(Q.frame(unary(i)+b'\0'+unary(j)+b'\0'+unary(k)+b'\0'+unary(q)+b'\0'+b''.join(word(m,a) for a in A)+word(m,b)+b''.join(word(k,z) for z in B)+b''.join(word(m,z) for z in L)+b''.join(word(k,z) for z in tab)))
 C=[ctrl[i] for i in chosen]
 cs=b''.join(Q.frame(word(len(eq if sel is None else G.branch(eq,C,sel,t)),w)) for t,w in enumerate(certs))
 return b''.join(Q.frame(f) for f in (unary(m),unary(v),b''.join(data),word(len(edges),sum(1<<i for i in chosen)),cs))

def checked_nonlinear(payload,N):
 # Dimensions and table counts checked before constructing matrices/circuits.
 # NLG minimum 8 root bits also simplifies uniform cap.
 try:
  if N<8:return None
  f=frames(payload)
  if len(f)!=5 or any(b!=1 for b in f[0]+f[1]):return None
  m,v=len(f[0]),len(f[1])
  if min(m,v)<1 or m*v>N:return None
  es=frames(f[2]);e=len(es)
  if e*m>N or len(f[3])!=e:return None
  edges=[];table_cost=0;sumq=0
  for dat in es:
   j=0
   def readunary():
    nonlocal j
    t=j
    while j<len(dat) and dat[j]==1:j+=1
    if j==len(dat):raise ValueError('missing delimiter')
    a=j-t;j+=1;return a
   x,y,k,q=[readunary() for _ in range(4)]
   if max(x,y)>=v or k>N or q>N or (k==0 and q!=0):return None
   # k positive implies 2^q explicitly paid truth rows.
   if k and (q>N.bit_length() or (1<<q)*k>N):return None
   table_cost+=k*(1<<q);sumq+=q
   if table_cost>N or sumq>N:return None
   if len(dat)-j!=m*m+m+m*k+m*q+k*(1<<q):return None
   def block(n,w):
    nonlocal j
    r=tuple(integer(dat[j+w*i:j+w*(i+1)]) for i in range(n));j+=n*w;return r
   A=block(m,m);b=block(1,m)[0];B=block(m,k);L=block(q,m);tab=block(1<<q,k)
   z=(x,y,A,b,B,L,tab)
   if G.dims(z)!=k:return None
   # Both inverse identities checked on original linear edge.
   inv=H.H.inverse((A,b))
   if H.H.comp((A,b),inv)!=H.H.identity(m) or H.H.comp(inv,(A,b))!=H.H.identity(m):return None
   edges.append(z)
  D,P,eq,ctrl=G.data(m,v,edges)
  chosen=[i for i,b in enumerate(f[3]) if b]
  C=[ctrl[i] for i in chosen]
  cs=frames(f[4])
  if G.echelon(eq) is None:sel=None;arity=1
  else:
   sel=G.selector(eq,C);h=len(sel)
   # No giant shift before proving branch count can be paid in root size.
   if h>(N*N).bit_length():return None
   arity=1<<h
   if arity>N*N:return None
  if len(cs)!=arity:return None
  for t,b in enumerate(cs):
   rows=eq if sel is None else G.branch(eq,C,sel,t)
   if len(b)!=len(rows):return None
   z=integer(b)
   if z.bit_count()>D+1 or not G.verify(D,rows,z):return None
  F=raw_network(m,v,edges)
  if len(F)>N:return None
  return m,v,tuple(edges),tuple(chosen),F
 except (ValueError,IndexError,TypeError,StopIteration,AssertionError,OverflowError):return None

def decide_nonlinear(m,v,edges,chosen=None):
 F=raw_network(m,v,edges);N=len(F)
 D,P,eq,ctrl=G.data(m,v,edges)
 chosen=tuple(range(len(edges))) if chosen is None else tuple(sorted(set(chosen)))
 C=[ctrl[i] for i in chosen]
 if G.echelon(eq) is None:
  sel=None;cs=(G.contradiction(D,eq),)
 else:
  sel=G.selector(eq,C);h=len(sel)
  if h>(N*N).bit_length() or 1<<h>N*N:return F,None,None
  cs=[]
  for t in range(1<<h):
   rows=G.branch(eq,C,sel,t);z=G.contradiction(D,rows);cs.append(z)
   if z is None:
    # Positive iff full guard list used; otherwise try this actual candidate only.
    y=solve(tuple(a for a,b in rows),tuple(b for a,b in rows),D)
    X=integer(y);labels=[G.mat(P[i][0],X)^P[i][1] for i in range(v)]
    if G.val(edges,labels):
     w=mark(G.encode(m,v,edges).assignment(G.rawlabels(m,labels)))
     assert Q.val(F,w);return F,w,None
  if any(z is None for z in cs):return F,None,None
 p=descriptor(m,v,edges,chosen,sel,cs)
 assert checked_nonlinear(p,N) is not None
 return F,None,p
