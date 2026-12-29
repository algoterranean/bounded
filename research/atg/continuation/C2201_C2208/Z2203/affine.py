"""Exact ordinary FP relative certificate for actual raw J(affine pullback)."""
from pathlib import Path
import sys
from dataclasses import dataclass
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(BASE/'C1505_C1512/A1510'))
import closure2sat as raw

def binary(w):return all(b in (0,1) for b in w)
def enc(C):return bytes(raw.encode(tuple(tuple(c) for c in C)))
def mark(w):return bytes(raw.mark(tuple(w)))
def parsed(F):
 if not binary(F):return None
 return raw.parse(F)
def rank(rows):
 piv={}
 for x in rows:
  while x:
   i=x.bit_length()-1
   if i in piv:x^=piv[i]
   else:piv[i]=x;break
 return len(piv)
def bit(a,j):return (a>>j)&1
def xor_clauses(x,y,z):
 # all four forbidden triples, in actual raw literal convention
 return tuple(tuple((v,1-b) for v,b in zip((x,y,z),(a,b,c))) for a in (0,1) for b in (0,1) for c in (0,1) if c!=(a^b))
@dataclass
class Layout:
 inputs:int
 guardWidth:int
 outputs:tuple
 gates:tuple
 width:int

def build(A,L,s,n,guard=mark(())):
 C=parsed(A);D=parsed(guard)
 if C is None or D is None:raise ValueError('invalid raw')
 m=raw.width(C);k=raw.width(D)
 if n<m or len(L)!=m or len(s)!=m or not binary(s) or any(x<0 or x.bit_length()>n for x in L) or rank(L)!=m:raise ValueError('not surjective')
 # First n bits are y; next k bits are independent public guard variables.
 out=[((i,0),(i,1)) for i in range(n+k)]
 out += [tuple((n+i,b) for i,b in cl) for cl in D]
 p=n+k;outputs=[];gates=[]
 for row,off in zip(L,s):
  r=p;p+=1;out.append(((r,off),));gates.append(('const',r,off))
  for j in range(n):
   if bit(row,j):
    z=p;p+=1;out.extend(xor_clauses(r,j,z));gates.append(('xor',z,r,j));r=z
  outputs.append(r)
 out += [tuple((outputs[i],b) for i,b in cl) for cl in C]
 G=enc(out);layout=Layout(n,k,tuple(outputs),tuple(gates),p)
 assert raw.width(parsed(G))==p
 H=enc((((0,0),(0,1)),)+tuple(((0,1),)+tuple((v+1,b) for v,b in cl) for cl in parsed(G)))
 J=enc(parsed(H)+(((0,0),),))
 return G,H,J,layout

def certificate(n,L,s,guard=mark(()),guardW=mark(())):
 # Actual paid unary n avoids a hidden exponential expansion on malformed cert.
 flat=bytes(bit(x,j) for x in L for j in range(n))
 return mark(Q.frame(bytes([1])*n)+Q.frame(flat)+Q.frame(bytes(s))+Q.frame(guard)+Q.frame(guardW))

def decode_cert(A,c):
 if not binary(c):return None
 u=raw.unmark(c)
 if u is None:return None
 p=0;fields=[]
 for _ in range(5):
  a=p
  while p<len(u) and u[p]==1:p+=1
  if p==len(u):return None
  l=p-a;p+=1
  if l>len(u)-p:return None
  fields.append(bytes(u[p:p+l]));p+=l
 if p!=len(u):return None
 name,bits,s,g,gW=fields
 if any(b!=1 for b in name):return None
 C=parsed(A)
 if C is None:return None
 n=len(name);m=raw.width(C)
 if n<m or len(bits)!=n*m or len(s)!=m or not Q.val(g,gW):return None
 L=tuple(sum((bits[i*n+j]<<j) for j in range(n)) for i in range(m))
 if rank(L)!=m:return None
 return n,L,tuple(s),g,gW

def verify(A,J,c):
 d=decode_cert(A,c)
 if d is None:return False
 n,L,s,g,gW=d
 try:return J==build(A,L,s,n,g)[2]
 except ValueError:return False

def project(A,J,c,u):
 d=decode_cert(A,c)
 if d is None:return bytes()
 n,L,s,g,gW=d
 G,H,J0,layout=build(A,L,s,n,g)
 if J!=J0 or not Q.val(J,u):return bytes()
 z=raw.unmark(u)
 if not z or z[0]!=0:return bytes()
 w=mark(tuple(z[x+1] for x in layout.outputs))
 # This check is redundant given exact raw gate semantics; preserve actual Val.
 return w if Q.val(A,w) else bytes()

def solve(L,target,n):
 # Exact Gaussian elimination, free vars zero. No exponential solver.
 rows=[x|(int(t)<<n) for x,t in zip(L,target)]
 piv=[];i=0
 for j in range(n):
  k=next((k for k in range(i,len(rows)) if bit(rows[k],j)),None)
  if k is None:continue
  rows[i],rows[k]=rows[k],rows[i]
  for k in range(len(rows)):
   if k!=i and bit(rows[k],j):rows[k]^=rows[i]
  piv.append(j);i+=1
 for x in rows[i:]:
  if bit(x,n):raise ValueError('inconsistent')
 y=[0]*n
 for j,x in zip(piv,rows):y[j]=bit(x,n)
 return tuple(y)

def assign(layout,y,z):
 assert len(y)==layout.inputs and len(z)==layout.guardWidth
 a=list(y)+list(z)
 for row in layout.gates:
  tag,p,*xs=row;assert p==len(a)
  a.append(xs[0] if tag=='const' else a[xs[0]]^a[xs[1]])
 assert len(a)==layout.width
 return tuple(a)

def lift(A,c,w):
 d=decode_cert(A,c)
 if d is None or not Q.val(A,w):return bytes()
 n,L,s,g,gW=d
 G,H,J,layout=build(A,L,s,n,g)
 a=raw.unmark(w);z=raw.unmark(gW)
 y=solve(L,tuple(x^b for x,b in zip(a,s)),n)
 u=mark((0,)+assign(layout,y,z))
 assert Q.val(J,u) and project(A,J,c,u)==w
 return u
