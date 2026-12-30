"""Actual explicit Boolean-verifier product/Furer Cartesian relative receipt."""
from pathlib import Path
from itertools import product
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2241_C2248/Z2243'))
from rado_core import Circuit
from closure import Q,raw,mark,frames,enc
from holonomy import unary,word,integer

def U(n):return unary(n)+b'\0'
def readu(dat,i):
 j=i
 while i<len(dat) and dat[i]==1:i+=1
 if i==len(dat):raise ValueError('missing unary')
 return i-j,i+1

# Constant false/true, NOT, AND, XOR: paid circuit with inputs x||p.
ARITY=(0,0,1,2,2)
def circuit_valid(b,w,gates,out):
 if b<1 or w<1 or not 0<=out<b+w+len(gates):return False
 return all(0<=op<len(ARITY) and len(ins)==ARITY[op] and all(0<=i<b+w+j for i in ins) for j,(op,ins) in enumerate(gates))
def emit_base(c,inp,gates,out):
 v=list(inp)
 for op,ins in gates:
  a=tuple(v[i] for i in ins)
  fn=(lambda:0,lambda:1,lambda x:1-x,lambda x,y:x&y,lambda x,y:x^y)[op]
  v.append(c.gate(a,fn))
 return v[out]

def primary_count(b,w,d,c,L):return c*d*b+L*(c+d*w)
def builder(b,w,d,c,S,gates,out):
 """Original actual factorized product formula, exact deterministic gates."""
 B=d*b;W=d*w;n=primary_count(b,w,d,c,len(S));cc=Circuit(n)
 z=cc.gate((),lambda:0)
 for j,s in enumerate(S):
  off=c*B+j*(c+W);sel=tuple(range(off,off+c))
  cc.C.append(tuple((i,1) for i in sel))
  cc.C.extend(((a,0),(bb,0)) for k,a in enumerate(sel) for bb in sel[k+1:])
  p0=off+c
  for k in range(d):
   x=[]
   for u in range(b):
    a=z
    for i,t in enumerate(sel):
     zbit=i*B+k*b+u
     hit=cc.gate((t,zbit),lambda x,y:x&y)
     a=cc.gate((a,hit),lambda x,y:x^y)
    if (s[k]>>u)&1:a=cc.gate((a,),lambda x:1-x)
    x.append(a)
   p=list(range(p0+k*w,p0+(k+1)*w))
   acc=emit_base(cc,x+p,gates,out);cc.C.append(((acc,1),))
 return cc

def marked(c):return mark(c.raw())
def actual_left(F):
 # Exact same literal first-left convention as existing grammar (J).
 from closure import jF
 return jF(F)

def bounded_pow(x,d,cap):
 a=1
 if x<1 or d<1:return None
 for _ in range(d):
  if a>cap//x:return None
  a*=x
 return a

def palette_rows(S,d):
 L=len(S)
 return tuple(tuple(S[j][k] for k,j in enumerate(js)) for js in product(range(L),repeat=d))

def descriptor(b,w,d,c,S,gates,out):
 g=b''.join(Q.frame(bytes((op>>j)&1 for j in range(3))+b''.join(U(i) for i in ins)) for op,ins in gates)
 s=b''.join(word(b,v) for row in S for v in row)
 return b''.join(Q.frame(x) for x in (unary(b),unary(w),unary(d),unary(c),s,g,unary(out)))

def checked_cart(anchor,p,N):
 try:
  if N<8 or len(p)>N*N:return None
  f=frames(p)
  if len(f)!=7 or any(x!=1 for j in (0,1,2,3,6) for x in f[j]):return None
  b,w,d,c=(len(f[j]) for j in range(4));out=len(f[6]);M=len(anchor)
  if min(b,w,d,c)<1 or d<2 or b*d>N or c*d*b>N:return None
  if len(f[4])%(b*d):return None
  L=len(f[4])//(b*d)
  if L<1 or primary_count(b,w,d,c,L)>N:return None
  # Explicit anchor paid sizes guard every Cartesian enumeration.
  a=bounded_pow(c,d,M);Rlen=bounded_pow(L,d,M)
  if a is None or Rlen is None or primary_count(b,w,d,a,Rlen)>M:return None
  gs=frames(f[5])
  if len(gs)>N:return None
  gates=[]
  for j,dat in enumerate(gs):
   if len(dat)<3:return None
   op=integer(dat[:3]);i=3;ins=[]
   if not 0<=op<len(ARITY):return None
   while i<len(dat):
    u,i=readu(dat,i)
    if u>=b+w+j:return None
    ins.append(u)
   if len(ins)!=ARITY[op]:return None
   gates.append((op,tuple(ins)))
  if not circuit_valid(b,w,gates,out):return None
  S=tuple(tuple(integer(f[4][(j*d+k)*b:(j*d+k+1)*b]) for k in range(d)) for j in range(L))
  R=palette_rows(S,d)
  source=builder(b,w,d,c,S,gates,out)
  F=actual_left(marked(source))
  if len(F)>N:return None
  target=builder(b,w,d,a,R,gates,out)
  if marked(target)!=anchor:return None
  return F,(b,w,d,c,a,S,target)
 except (ValueError,TypeError,IndexError,OverflowError,AssertionError):return None

def project_cart(anchor,F,layout,wt):
 try:
  b,w,d,c,a,S,target=layout;B=d*b;W=d*w;L=len(S)
  if not Q.val(F,wt):return bytes()
  x=raw.unmark(wt)[1:] # actual first-left drop
  z=[tuple(x[i*B:(i+1)*B]) for i in range(c)]
  ans=[]
  for j in range(L):
   off=c*B+j*(c+W);sel=x[off:off+c]
   if sum(sel)!=1:return bytes()
   ans.append((sel.index(1),tuple(x[off+c:off+c+W])))
  out=[]
  # All c^d paid spliced pads, lexicographic actual index tuple.
  for js in product(range(c),repeat=d):
   out.extend(bit for k,i in enumerate(js) for bit in z[i][k*b:(k+1)*b])
  for js in product(range(L),repeat=d):
   idx=0
   for j in js:idx=idx*c+ans[j][0]
   out.extend(int(i==idx) for i in range(a))
   out.extend(bit for k,j in enumerate(js) for bit in ans[j][1][k*w:(k+1)*w])
  wA=mark(target.assignment(tuple(out)))
  return wA if Q.val(anchor,wA) else bytes()
 except (ValueError,IndexError,TypeError,AssertionError):return bytes()

def cart_evidence(b,w,d,c,S,gates,out):
 F=actual_left(marked(builder(b,w,d,c,S,gates,out)))
 anchor=marked(builder(b,w,d,c**d,palette_rows(S,d),gates,out))
 p=descriptor(b,w,d,c,S,gates,out)
 return F,anchor,p if checked_cart(anchor,p,len(F)) is not None else None

def source_witness(b,w,d,c,S,gates,out,pads,ans):
 # Actual witness input: complete supplied pad and response bits, genuine Val verified.
 B=d*b;W=d*w
 if len(pads)!=c or any(len(z)!=B for z in pads) or len(ans)!=len(S):raise ValueError('bad pads')
 x=[v for z in pads for v in z]
 for i,r in ans:
  if not 0<=i<c or len(r)!=W:raise ValueError('bad response')
  x.extend(int(j==i) for j in range(c));x.extend(r)
 cc=builder(b,w,d,c,S,gates,out);F=actual_left(marked(cc))
 wt=mark((0,)+cc.assignment(tuple(x)))
 return wt if Q.val(F,wt) else None
