"""Finite symbolic resource certificate for actual extracted XOR/AND circuit
core projection. Inputs active switch bits; frozen record signs substituted.
Affine forms use bit0 constant, bit j+1 variable j incl unique AND-lift aux.
"""
class DAG:
 def __init__(self,n):
  self.n=n;self.g=[('input',i) for i in range(n)]
 def add(self,a,b):self.g.append(('xor',a,b));return len(self.g)-1
 def mul(self,a,b):self.g.append(('and',a,b));return len(self.g)-1
 def const(self,a):self.g.append(('const',a));return len(self.g)-1
 def neg(self,a):return self.add(a,self.const(1))
 def eval(self,x,roots):
  w=[]
  for op,*a in self.g:
   if op=='input':w.append(x[a[0]])
   elif op=='const':w.append(a[0])
   elif op=='xor':w.append(w[a[0]]^w[a[1]])
   else:w.append(w[a[0]]&w[a[1]])
  return tuple(w[i] for i in roots)
def normalize(G,roots,active,frozen,cert=False):
 """Exact backward cone, forward affine/aux forms and output affine rank.
 All nonactive reachable inputs must be explicitly frozen (e.g. constants
 or prior sign/guard values maintained by triangular proof)."""
 h=len(active);assert len(set(active))==h
 live=set();todo=list(roots)
 while todo:
  i=todo.pop()
  if i in live:continue
  live.add(i);op,*a=G.g[i]
  if op in ('xor','and'):todo.extend(a)
 forms={};aux=[];loc={i:k+1 for k,i in enumerate(active)}
 for i in sorted(live):
  op,*a=G.g[i]
  if op=='input':
   v=a[0];forms[i]=1<<loc[v] if v in loc else frozen[v]
  elif op=='const':forms[i]=a[0]
  else:
   A,B=(forms[j] for j in a)
   if op=='xor':forms[i]=A^B
   elif not A or not B:forms[i]=0
   elif A==1:forms[i]=B
   elif B==1 or A==B:forms[i]=A
   elif A^B==1:forms[i]=0
   else:
    aux.append((A,B));forms[i]=1<<(h+len(aux))
 O=[forms[i] for i in roots]
 basis={}
 for a in O:
  a>>=1
  while a:
   p=a.bit_length()-1
   if p not in basis:basis[p]=a;break
   a^=basis[p]
 return (O,aux,len(basis),len(live),forms) if cert else (O,aux,len(basis),len(live))
def eval_forms(h,O,aux,x):
 b=1+sum(int(v)<<(j+1) for j,v in enumerate(x))
 ev=lambda a:(a&b).bit_count()%2
 for i,(a,c) in enumerate(aux):
  b|=(ev(a)&ev(c))<<(h+i+1)
 return tuple(ev(a) for a in O)
def check(G,roots,active,frozen):
 O,aux,rho,live=normalize(G,roots,active,frozen)
 from itertools import product
 fiber=[]
 for x in product((0,1),repeat=len(active)):
  w=[frozen.get(i,0) for i in range(G.n)]
  for i,v in zip(active,x):w[i]=v
  v=G.eval(w,roots);u=eval_forms(len(active),O,aux,x)
  assert v==u
  if x==(0,)*len(x):base=v
  if v==base:fiber.append(x)
 return len(aux),rho,live,fiber

def verify_certificate(G,roots,active,frozen,packet):
 """Independent local checker: no truth-table or SAT search. Every relevant
 gate form exactly equals the declared affine recurrence or fresh aux.
 A smaller certificate cannot omit a reachable gate or understate rank."""
 O,aux,rho,live_count,forms=packet
 h=len(active);loc={i:k+1 for k,i in enumerate(active)}
 expected=set();todo=list(roots)
 while todo:
  i=todo.pop()
  if i in expected:continue
  if not 0<=i<len(G.g):return False
  expected.add(i)
  op,*args=G.g[i]
  if op in ("xor","and"):
   if any(a>=i for a in args):return False
   todo.extend(args)
 if set(forms)!=expected or len(expected)!=live_count:return False
 used=0
 for i in sorted(expected):
  op,*args=G.g[i];f=forms[i]
  if op=="input":
   a=args[0]
   if a not in loc and a not in frozen:return False
   q=1<<loc[a] if a in loc else frozen[a]
  elif op=="const":q=args[0]
  else:
   a,b=(forms[j] for j in args)
   if op=="xor":q=a^b
   elif not a or not b:q=0
   elif a==1:q=b
   elif b==1 or a==b:q=a
   elif a^b==1:q=0
   else:
    if used>=len(aux) or aux[used]!=(a,b):return False
    used+=1;q=1<<(h+used)
  if f!=q:return False
 if used!=len(aux) or O!=[forms[i] for i in roots]:return False
 # Independent column-based GF2 elimination on output coefficient matrix.
 A=[[(f>>(j+1))&1 for j in range(h+used)] for f in O];r=0
 for j in range(h+used):
  p=next((i for i in range(r,len(A)) if A[i][j]),None)
  if p is None:continue
  A[r],A[p]=A[p],A[r]
  for i in range(r+1,len(A)):
   if A[i][j]:A[i]=[x^y for x,y in zip(A[i],A[r])]
  r+=1
 return r==rho
