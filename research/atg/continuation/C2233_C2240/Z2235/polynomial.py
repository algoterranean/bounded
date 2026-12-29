"""Exact paid degree-two PC absolute negative leaf, original G2228 compiler."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2225_C2232/Z2227'))
sys.path.insert(0,str(BASE/'C2217_C2224/Z2219'))
import nonlinear_core as G
import pc_core as P
import holonomy as H
from closure import Q,raw,mark,frames
from holonomy import unary,word,integer

def U(n):return unary(n)+b'\0'

def graph_payload(m,v,E):
 es=[]
 for i,j,A,b,B,L,table in E:
  k=G.dims((i,j,A,b,B,L,table));q=len(L)
  es.append(Q.frame(U(i)+U(j)+U(k)+U(q)+b''.join(word(m,a) for a in A)+word(m,b)+b''.join(word(k,a) for a in B)+b''.join(word(m,a) for a in L)+b''.join(word(k,a) for a in table)))
 return b''.join(es)

def readu(data,i):
 j=i
 while i<len(data) and data[i]==1:i+=1
 if i==len(data):raise ValueError('missing unary terminator')
 return i-j,i+1

def checked_graph(m,v,p,N):
 if min(m,v)<1 or m*v>N:return None
 es=frames(p)
 if len(es)*m>N:return None
 E=[];sumq=tablecost=0
 for dat in es:
  i=0
  def u():
   nonlocal i
   x,i=readu(dat,i);return x
  x,y,k,q=u(),u(),u(),u()
  # Fixed arity 2 bound keeps raw-to-ANF generator construction polynomial.
  if max(x,y)>=v or k>N or q>2 or (k==0 and q):return None
  sumq+=q;tablecost+=k*(1<<q)
  if sumq>N or tablecost>N:return None
  if len(dat)-i!=m*m+m+m*k+m*q+k*(1<<q):return None
  def block(n,w):
   nonlocal i
   a=tuple(integer(dat[i+t*w:i+(t+1)*w]) for t in range(n));i+=n*w;return a
  A=block(m,m);b=block(1,m)[0];B=block(m,k);L=block(q,m);table=block(1<<q,k)
  edge=x,y,A,b,B,L,table
  if G.dims(edge)!=k:return None
  inv=H.H.inverse((A,b))
  if H.H.comp((A,b),inv)!=H.H.identity(m) or H.H.comp(inv,(A,b))!=H.H.identity(m):return None
  E.append(edge)
 return tuple(E)

def status_bytes(status):
 return b'' if status is None else U(status[0])+U(status[1])

def raw_net(m,v,E,status=None):
 c=G.encode(m,v,E)
 if status is not None:
  a,b=status
  # Exact G2228 two-bit counter circuit and fixed target 2.
  lo=c.gate((a,b),lambda x,y:x^y);hi=c.gate((a,b),lambda x,y:x&y)
  c.C.extend((((lo,0),),((hi,1),)))
 return mark(c.raw())

def ops_bytes(ops):
 S=[]
 for typ,a in ops:
  if typ=='input':d=bytes((0,0))+U(a)
  elif typ=='xor':d=bytes((1,0))+b''.join(U(x) for x in a)
  elif typ=='mul':d=bytes((0,1))+U(a[0])+U(a[1])
  else:raise ValueError('bad operation')
  S.append(Q.frame(d))
 return b''.join(S)

def verify_ops(r,gens,rawops,N):
 if len(rawops)>N*N:return False
 fs=frames(rawops)
 if not fs or len(fs)>N:return False
 rows=[]
 for op in fs:
  if len(op)<2:return False
  tag=integer(op[:2]);i=2;args=[]
  while i<len(op):
   a,i=readu(op,i);args.append(a)
  if tag==0:
   if len(args)!=1 or args[0]>=len(gens):return False
   p=gens[args[0]]
  elif tag==1:
   if any(a>=len(rows) for a in args):return False
   p=P.ZERO
   for j in args:p^=rows[j]
  elif tag==2:
   if len(args)!=2 or args[0]>=len(rows) or args[1]>=r:return False
   p=P.mul(rows[args[0]],P.V(args[1]))
  else:return False
  if P.deg(p)>2:return False
  rows.append(p)
 return rows[-1]==P.ONE

def pc_payload(m,v,E,ops,status=None):
 return b''.join(Q.frame(x) for x in (unary(m),unary(v),graph_payload(m,v,E),status_bytes(status),ops_bytes(ops)))

def checked_pc(payload,N):
 try:
  if N<8:return None
  f=frames(payload)
  if len(f)!=5 or any(x!=1 for x in f[0]+f[1]) or len(f[4])>N*N:return None
  m,v=len(f[0]),len(f[1])
  E=checked_graph(m,v,f[2],N)
  if E is None:return None
  status=None
  if f[3]:
   a,i=readu(f[3],0);b,i=readu(f[3],i)
   if i!=len(f[3]) or a>=m or b>=m or a==b:return None
   status=a,b
  sts=None if status is None else [(0,1<<j,0) for j in status]
  chart=P.gauged(m,v,E,sts,s=2,d=2)
  if chart is None:return None # old HOL/NLG handles linear contradictions
  r,gens,_=chart
  if not verify_ops(r,gens,f[4],N):return None
  F=raw_net(m,v,E,status)
  if len(F)>N:return None
  return F
 except (ValueError,IndexError,TypeError,StopIteration,OverflowError,AssertionError):return None

def pc_evidence(m,v,E,ops,status=None):
 F=raw_net(m,v,E,status);p=pc_payload(m,v,E,ops,status)
 return F,p if checked_pc(p,len(F))==F else None
