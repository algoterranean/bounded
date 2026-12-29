"""D2010 sparse normalization bidirectional actual ER clause receipts.
Generator and separate explicit line checker. Original and image raw inputs
must match actual D2010 legal grammar and deterministic transformation."""
import sys
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2009_C2016/D2010'))
import sparse_source as S
N=S.N
def clause(*l):return frozenset(l)
def lit(v,b):return (v+1)*(1 if b else -1)
def transform(C):
 n=S.width(C);L=sum(map(len,C));copies=[];acts=[];groups=[];names=[];i=0
 for c in C:
  cs=[];aa=[]
  for v,b in c:
   cs.append(lit(n+i,b));aa.append(n+L+i+1);names.append(v+1);i+=1
  copies.append(cs);acts.append(aa)
 G0,_=S.spec(C)
 G=[clause(*(lit(n+v,b) for v,b in c)) for c in G0]
 F=[clause(*(lit(v,b) for v,b in c)) for c in C]
 # Ordered gate extension definitions.
 fd=[]
 for i,v in enumerate(names):
  x=n+i+1;fd.extend([clause(-x,v),clause(x,-v)])
 for c,a in zip(copies,acts):
  for j,(l,z) in enumerate(zip(c,a)):
   fd.append(clause(-z,-l))
   if j==0:fd.append(clause(z,l))
   else:fd.extend([clause(-z,a[j-1]),clause(z,-a[j-1],l)])
 bd=[]
 for v in range(1,n+1):
  if v in names:
   c=n+names.index(v)+1;bd.extend([clause(-v,c),clause(v,-c)])
  else:bd.append(clause(-v)) # original unused slot deterministically zero
 return n,L,F,G,fd,bd,copies,acts,names

class Proof:
 def __init__(self,base,defs):
  self.base=base;self.defs=defs;self.lines=[];self.data=[];self.index={}
  for tag,ls in [('input',base),('def',defs)]:
   for i,c in enumerate(ls):self.add(c,(tag,i))
 def add(self,c,r):
  i=len(self.lines);self.lines.append(c);self.data.append(r);self.index.setdefault(c,i);return i
 def find(self,c):return self.index[c]
 def res(self,i,j,p):
  a,b=self.lines[i],self.lines[j]
  assert p in a and -p in b
  return self.add((a-{p})|(b-{-p}),('res',i,j,p))
 def weak(self,i,c):
  assert self.lines[i]<=c
  if self.lines[i]==c:return i
  return self.add(c,('weak',i))
 def subst(self,i,old,new,imp):
  # imp derives ¬old ∨ new, proven in earlier line.
  return self.res(i,imp,old)
 def checked(self,goals,out):
  return verify(self.base,self.defs,self.lines,self.data,goals,out)

def verify(base,defs,lines,data,goals,out):
 # Independent local receipt replay: no calls to proof generation.
 if len(lines)!=len(data):return False
 for k,(c,r) in enumerate(zip(lines,data)):
  if not isinstance(c,frozenset) or 0 in c:return False
  if r[0] in ('input','def'):
   a=base if r[0]=='input' else defs
   if len(r)!=2 or not 0<=r[1]<len(a) or c!=a[r[1]]:return False
  elif r[0]=='res':
   if len(r)!=4:return False
   _,i,j,p=r
   if not 0<=i<k or not 0<=j<k or p not in lines[i] or -p not in lines[j]:return False
   a=set(lines[i]);a.remove(p);b=set(lines[j]);b.remove(-p)
   if c!=frozenset(a|b):return False
  elif r[0]=='weak':
   if len(r)!=2 or not 0<=r[1]<k or not lines[r[1]]<=c:return False
  else:return False
 return len(goals)==len(out) and all(0<=i<len(lines) and lines[i]==c for i,c in zip(out,goals))

def forward(C):
 n,L,F,G,fd,bd,copies,acts,names=transform(C);P=Proof(F,fd);out=[]
 for C0,cl,aa in zip(C,copies,acts):
  if not cl:out.append(P.find(clause()));continue
  # Every chain clause except terminal is an actual deterministic definition.
  for j,(l,z) in enumerate(zip(cl,aa)):
   out.append(P.find(clause(l,z) if j==0 else clause(-aa[j-1],l,z)))
  # Original clause forces final prefix-failure bit false.  Substitute each
  # distinct old signed literal by one actual corresponding copy direction.
  f=clause(*(lit(v,b) for v,b in C0));r=P.find(f)
  seen=set()
  for (v,b),l in zip(C0,cl):
   x=lit(v,b)
   if x in seen:continue
   seen.add(x);r=P.subst(r,x,l,P.find(clause(-x,l)))
  r=P.weak(r,clause(*cl))
  # Derive a_final -> ¬l_i via chain definitions.
  final=aa[-1]
  for l,z in zip(cl,aa):
   s=P.find(clause(-z,-l))
   j=aa.index(z)
   for later in aa[j+1:]:
    prev=aa[aa.index(later)-1];s=P.res(P.find(clause(-later,prev)),s,prev)
   assert P.lines[s]==clause(-final,-l)
   r=P.res(r,s,l)
  assert P.lines[r]==clause(-final);out.append(r)
 # The actual directed cycle clauses follow from the same-copy definitions.
 for i,v in enumerate(names):
  j=next((j for j in range(i+1,L) if names[j]==v),names.index(v))
  a,b=n+i+1,n+j+1
  out.append(P.res(P.find(clause(-a,v)),P.find(clause(-v,b)),v))
 assert P.checked(G,out)
 return P,out

def backward(C):
 n,L,F,G,fd,bd,copies,acts,names=transform(C);P=Proof(G,bd);out=[]
 # Exact directed cycle implications to/from fixed earliest copy representative.
 eq={}
 for i,v in enumerate(names):
  grp=[j for j,x in enumerate(names) if x==v]
  a=n+i+1;rep=n+grp[0]+1
  def path(i,j):
   assert i!=j
   k=grp.index(i);z=grp[(k+1)%len(grp)]
   r=P.find(clause(-(n+i+1),n+z+1))
   while z!=j:
    k=grp.index(z);t=grp[(k+1)%len(grp)]
    r=P.res(r,P.find(clause(-(n+z+1),n+t+1)),n+z+1);z=t
   return r
  if a==rep:
   eq[a]=P.find(clause(-a,v));eq[-a]=P.find(clause(a,-v))
  else:
   eq[a]=P.res(path(i,grp[0]),P.find(clause(-rep,v)),rep)
   eq[-a]=P.res(P.find(clause(-v,rep)),path(grp[0],i),rep)
 for C0,cl,aa in zip(C,copies,acts):
  if not cl:out.append(P.find(clause()));continue
  r=P.find(clause(cl[0],aa[0]))
  for j in range(1,len(cl)):r=P.res(r,P.find(clause(-aa[j-1],cl[j],aa[j])),aa[j-1])
  r=P.res(r,P.find(clause(-aa[-1])),aa[-1])
  assert P.lines[r]==clause(*cl)
  for (v,b),l in zip(C0,cl):r=P.subst(r,l,lit(v,b),eq[l])
  assert P.lines[r]==clause(*(lit(v,b) for v,b in C0));out.append(r)
 assert P.checked(F,out)
 return P,out
def encode_receipt(P,out):
 import json
 return json.dumps([list(map(sorted,P.lines)),P.data,out],separators=(',',':')).encode()

def verify_bytes(Fraw,Kraw,blob,rev=False):
 import json
 try:
  C=S.rawparse(Fraw);n,L,F,G,fd,bd,_,_,_=transform(C)
  # Match actual emitted K's full ordered raw syntax, including duplicates.
  Kactual=S.rawparse(Kraw)
  if tuple(Kactual)!=S.spec(C)[0]:return False
  K=[clause(*(lit(n+v,b) for v,b in c)) for c in Kactual]
  if K!=G:return False
  # No untrusted binary lengths allocate data: parse only actual explicit bytes.
  obj=json.loads(blob)
  if not isinstance(obj,list) or len(obj)!=3:return False
  lines,data,out=obj
  if not all(isinstance(z,list) for z in obj):return False
  if len(lines)!=len(data):return False
  if not all(isinstance(c,list) and all(type(x) is int and 0<abs(x)<=n+2*L for x in c)
             and c==sorted(set(c)) for c in lines):return False
  if not all(type(i) is int for i in out):return False
  for rr in data:
   if not isinstance(rr,list) or not rr or not isinstance(rr[0],str):return False
   if rr[0] not in ('input','def','res','weak'):return False
   if len(rr)!=(4 if rr[0]=='res' else 2):return False
   if not all(type(i) is int for i in rr[1:]):return False
  return verify(G if rev else F,bd if rev else fd,[frozenset(c) for c in lines],data,F if rev else G,out)
 except (AssertionError,ValueError,IndexError,TypeError,UnicodeError,RecursionError):
  return False

def actual_receipt(Fraw,Kraw,P,out,rev=False):
 return verify_bytes(Fraw,Kraw,encode_receipt(P,out),rev)
