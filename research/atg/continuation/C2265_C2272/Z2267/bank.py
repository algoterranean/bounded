"""Typed actual independent-pool bank and product-to-one-entry relative leaf."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2257_C2264/Z2259'))
import cartesian as T
from closure import Q,raw,mark,frames
from holonomy import unary,word,integer

def U(n):return unary(n)+b'\0'
def index_bits(i):return word(i.bit_length(),i)
def read_index(x):
 if x and x[-1]!=1:raise ValueError('noncanonical index')
 return integer(x)
def gate_payload(gates):
 return b''.join(Q.frame(bytes((op>>j)&1 for j in range(3))+b''.join(U(i) for i in ins)) for op,ins in gates)
def read_gates(b,w,dat,out,cap):
 gs=frames(dat)
 if len(gs)>cap:return None
 gates=[]
 for j,v in enumerate(gs):
  if len(v)<3:return None
  op=integer(v[:3]);i=3;ins=[]
  if op>=len(T.ARITY):return None
  while i<len(v):
   r,i=T.readu(v,i)
   if r>=b+w+j:return None
   ins.append(r)
  if len(ins)!=T.ARITY[op]:return None
  gates.append((op,tuple(ins)))
 return tuple(gates) if T.circuit_valid(b,w,gates,out) else None

def make_bank(b,w,C,pools,gates,out):
 # Exact literal raw entries; one fixed base verifier, same budget C.
 raws=tuple(T.marked(T.builder(b,w,1,C,tuple((r,) for r in R),gates,out)) for R in pools)
 packed=b''.join(Q.frame(x) for x in (unary(b),unary(w),unary(C),gate_payload(gates),unary(out),b''.join(Q.frame(b''.join(word(b,r) for r in R)) for R in pools),b''.join(Q.frame(A) for A in raws)))
 return packed,raws

def checked_bank(p):
 try:
  f=frames(p)
  if len(f)!=7 or any(v!=1 for i in (0,1,2,4) for v in f[i]):return None
  b,w,C,out=map(len,(f[0],f[1],f[2],f[4]))
  if min(b,w,C)<1:return None
  pools=frames(f[5]);raws=frames(f[6]);M=len(p)
  if not pools or len(pools)!=len(raws):return None
  gates=read_gates(b,w,f[3],out,M)
  if gates is None:return None
  R=[]
  for dat,A in zip(pools,raws):
   if not dat or len(dat)%b:return None
   L=len(dat)//b
   if T.primary_count(b,w,1,C,L)>len(A):return None
   rr=tuple(integer(dat[i:i+b]) for i in range(0,len(dat),b));R.append(rr)
   if T.marked(T.builder(b,w,1,C,tuple((r,) for r in rr),gates,out))!=A:return None
  return b,w,C,tuple(R),gates,out,tuple(raws)
 except (ValueError,TypeError,IndexError,OverflowError,AssertionError):return None

def projection_payload(i,d,c,S,slots,b):
 return b''.join(Q.frame(x) for x in (index_bits(i),unary(d),unary(c),b''.join(word(b,r) for s in S for r in s),b''.join(Q.frame(U(k)+word(b,delta)) for k,delta in slots)))

def checked_projection(B,p,N):
 try:
  if N<8 or len(p)>N*N:return None
  b,w,C,pools,gates,out,raws=B;f=frames(p)
  if len(f)!=5 or any(v!=1 for j in (1,2) for v in f[j]):return None
  i=read_index(f[0]);d,c=len(f[1]),len(f[2]);M=len(raws[i]) if i<len(raws) else 0
  if not M or min(d,c)<1 or d*b>N or c*d*b>N:return None
  if len(f[3])%(d*b):return None
  L=len(f[3])//(d*b)
  if L<1 or T.primary_count(b,w,d,c,L)>N:return None
  S=tuple(tuple(integer(f[3][(j*d+k)*b:(j*d+k+1)*b]) for k in range(d)) for j in range(L))
  ss=frames(f[4])
  if not ss or len(ss)>C//c:return None
  slots=[];seen=set()
  for dat in ss:
   k,z=T.readu(dat,0)
   if k>=d or len(dat)-z!=b:return None
   slot=k,integer(dat[z:])
   if slot in seen:return None
   seen.add(slot);slots.append(slot)
  lookup={}
  for l,(k,delta) in enumerate(slots):
   for j,s in enumerate(S):lookup.setdefault(s[k]^delta,(l,k,j))
  R=pools[i]
  if any(r not in lookup for r in R):return None
  F=T.actual_left(T.marked(T.builder(b,w,d,c,S,gates,out)))
  if len(F)>N:return None
  target=T.builder(b,w,1,C,tuple((r,) for r in R),gates,out)
  if T.marked(target)!=raws[i]:return None
  return F,(i,b,w,d,c,C,L,slots,R,lookup,target,raws[i])
 except (ValueError,TypeError,IndexError,OverflowError,AssertionError):return None

def project_bank(F,layout,wt):
 try:
  i,b,w,d,c,C,L,slots,R,lookup,target,A=layout
  if not Q.val(F,wt):return None
  x=raw.unmark(wt)[1:];B=d*b;W=d*w
  z=[tuple(x[j*B:(j+1)*B]) for j in range(c)];ans=[]
  for j in range(L):
   off=c*B+j*(c+W);sel=x[off:off+c]
   if sum(sel)!=1:return None
   ans.append((sel.index(1),tuple(x[off+c:off+c+W])))
  out=[]
  for k,delta in slots:
   for u in range(c):out.extend(a^((delta>>j)&1) for j,a in enumerate(z[u][k*b:(k+1)*b]))
  out.extend([0]*((C-len(slots)*c)*b))
  for r in R:
   l,k,j=lookup[r];u,p=ans[j];idx=l*c+u
   out.extend(int(t==idx) for t in range(C));out.extend(p[k*w:(k+1)*w])
  wa=mark(target.assignment(tuple(out)))
  return (i,wa) if Q.val(A,wa) else None
 except (ValueError,TypeError,IndexError,OverflowError,AssertionError):return None

def projection_evidence(bank,i,d,c,S,slots):
 B=checked_bank(bank)
 if B is None:raise ValueError('invalid typed bank')
 b,w,C,pools,gates,out,raws=B
 F=T.actual_left(T.marked(T.builder(b,w,d,c,S,gates,out)))
 p=projection_payload(i,d,c,S,slots,b)
 return F,p if checked_projection(B,p,len(F)) is not None else None
