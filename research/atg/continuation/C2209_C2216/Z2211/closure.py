"""Actual marked raw relative receipt closure. No arbitrary program verifier."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2201_C2208/Z2203'))
import affine as A
from affine import Q,raw,enc,mark,parsed,build,certificate,decode_cert
from dataclasses import dataclass
# Fixed tags, paid explicit postorder tree records, no DAG references.
ANCHOR,FALSE,RAW,AND,OR,J,PIN,AFF_G,AFF_J=range(9)
def width(F):
 c=parsed(F)
 if c is None:raise ValueError('illegal raw')
 return raw.width(c)
def shift(C,k):return tuple(tuple((i+k,b) for i,b in c) for c in C)
def andF(F,G):
 x=width(F);y=width(G)
 return enc(parsed(F)+shift(parsed(G),x)+(((x+y,0),(x+y,1)),))
def orF(F,G):
 x=width(F);width(G)
 return enc((((0,0),(0,1)),)+tuple(((0,1),)+c for c in shift(parsed(F),1))+tuple(((0,0),)+c for c in shift(parsed(G),1+x)))
def jF(F):
 width(F)
 H=enc((((0,0),(0,1)),)+tuple(((0,1),)+c for c in shift(parsed(F),1)))
 return enc(parsed(H)+(((0,0),),))
def pinF(F,p):
 n=width(F)
 if not p or any(i<0 or i>=n or b not in (0,1) for i,b in p):raise ValueError('illegal pin')
 return enc(parsed(F)+tuple(((i,b),) for i,b in p))
def pin_payload(p):
 return b''.join(Q.frame(bytes([1])*i+bytes([0,b])) for i,b in p)
def frames(data):
 i=0;out=[]
 if not A.binary(data):raise ValueError('nonbinary')
 while i<len(data):
  j=i
  while i<len(data) and data[i]==1:i+=1
  if i==len(data):raise ValueError('bad length')
  n=i-j;i+=1
  if n>len(data)-i:raise ValueError('truncated')
  out.append(bytes(data[i:i+n]));i+=n
 return out
def parse_pins(data):
 p=[]
 for f in frames(data):
  if len(f)<2 or f[-2]!=0 or any(b!=1 for b in f[:-2]):raise ValueError('bad pin')
  p.append((len(f)-2,f[-1]))
 return tuple(p)
def record(tag,payload=b''):
 if not 0<=tag<=8:raise ValueError('bad tag')
 return Q.frame(bytes((tag>>j)&1 for j in range(4))+bytes(payload))
def cert(*records):return mark(b''.join(records))
@dataclass
class Node:
 F:bytes
 neg:bool
 tag:int
 args:tuple
 payload:bytes=b''
 layout:object=None

def parse_tree(anchor,F,c):
 # Cap checked before materializing each operation; actual constructors
 # never shrink a child's raw formula. Width and matrix counts are paid.
 if len(c)>(len(F)+2)**6 or parsed(anchor) is None or parsed(F) is None or not A.binary(c):return None
 data=raw.unmark(c)
 if data is None:return None
 S=[]
 try:
  for rawrec in frames(data):
   if len(rawrec)<4:return None
   tag=sum(b<<j for j,b in enumerate(rawrec[:4]));p=rawrec[4:]
   if tag==ANCHOR:
    if p:return None
    node=Node(anchor,True,tag,())
   elif tag==FALSE:
    if p:return None
    node=Node(enc(((),)),True,tag,())
   elif tag==RAW:
    if parsed(p) is None:return None
    node=Node(p,False,tag,())
   elif tag in (AND,OR):
    if p or len(S)<2:return None
    v=S.pop();u=S.pop()
    neg=(u.neg or v.neg) if tag==AND else (u.neg and v.neg)
    f=andF(u.F,v.F) if tag==AND else orF(u.F,v.F)
    node=Node(f,neg,tag,(u,v))
   elif tag in (J,PIN,AFF_G,AFF_J):
    if not S:return None
    u=S.pop();layout=None
    if tag==J:
     if p:return None
     f=jF(u.F)
    elif tag==PIN:f=pinF(u.F,parse_pins(p))
    else:
     d=decode_cert(u.F,p)
     if d is None:return None
     n,L,s,g,gW=d
     if n<1:return None # strict growth even for zero-width input
     # Truth-preserving actual affine compiler; no hidden SAT witness.
     G,H,J0,layout=build(u.F,L,s,n,g)
     f=G if tag==AFF_G else J0
    node=Node(f,u.neg,tag,(u,),p,layout)
   else:return None
   if len(node.F)>len(F):return None
   S.append(node)
  if len(S)!=1 or S[0].F!=F or not S[0].neg:return None
  return S[0]
 except (ValueError,IndexError,OverflowError,TypeError):return None

def verify(anchor,F,c):return parse_tree(anchor,F,c) is not None

def project(anchor,F,c,w):
 node=parse_tree(anchor,F,c)
 if node is None or not Q.val(F,w):return bytes()
 # Iterative descent, one negative subtree per witness. Recompute and
 # validate child projection if any supplied input is malformed.
 while True:
  if node.tag==ANCHOR:return w if Q.val(anchor,w) else bytes()
  if node.tag in (FALSE,RAW):return bytes()
  b=raw.unmark(w)
  if b is None:return bytes()
  if node.tag==AND:
   u,v=node.args;x=width(u.F);y=width(v.F)
   if u.neg:node=u;w=mark(b[:x])
   else:node=v;w=mark(b[x:x+y])
  elif node.tag==OR:
   u,v=node.args;x=width(u.F)
   if b[0]==0:node=u;w=mark(b[1:1+x])
   else:node=v;w=mark(b[1+x:])
  elif node.tag==J:node=node.args[0];w=mark(b[1:])
  elif node.tag==PIN:node=node.args[0]
  elif node.tag in (AFF_G,AFF_J):
   off=int(node.tag==AFF_J)
   w=mark(tuple(b[i+off] for i in node.layout.outputs));node=node.args[0]
  else:return bytes()
  if not Q.val(node.F,w):return bytes()

def append_cert(c,tag,p=b''):
 data=raw.unmark(c)
 if data is None:raise ValueError('unmarked cert')
 return mark(bytes(data)+record(tag,p))
def join_cert(c,d,tag):
 x=raw.unmark(c);y=raw.unmark(d)
 if x is None or y is None:raise ValueError('unmarked cert')
 return mark(bytes(x)+bytes(y)+record(tag))
@dataclass
class Evidence:
 F:bytes
 w:bytes|None=None
 c:bytes|None=None

def andE(U,V):
 F=andF(U.F,V.F)
 if U.c is not None or V.c is not None:
  u=U.c if U.c is not None else cert(record(RAW,U.F));v=V.c if V.c is not None else cert(record(RAW,V.F))
  return Evidence(F,c=join_cert(u,v,AND))
 if U.w is not None and V.w is not None:return Evidence(F,w=mark(raw.unmark(U.w)+raw.unmark(V.w)+(0,)))
 return Evidence(F)
def orE(U,V):
 F=orF(U.F,V.F)
 if U.w is not None:return Evidence(F,w=mark((0,)+raw.unmark(U.w)+(0,)*width(V.F)))
 if V.w is not None:return Evidence(F,w=mark((1,)+(0,)*width(U.F)+raw.unmark(V.w)))
 if U.c is not None and V.c is not None:return Evidence(F,c=join_cert(U.c,V.c,OR))
 return Evidence(F)
def jE(U):
 F=jF(U.F)
 if U.c is not None:return Evidence(F,c=append_cert(U.c,J))
 if U.w is not None:return Evidence(F,w=mark((0,)+raw.unmark(U.w)))
 return Evidence(F)
def pinE(U,p):
 F=pinF(U.F,p)
 if U.c is not None:return Evidence(F,c=append_cert(U.c,PIN,pin_payload(p)))
 if U.w is not None and Q.val(F,U.w):return Evidence(F,w=U.w)
 return Evidence(F)
def affE(U,L,s,n,g=mark(()),gW=mark(()),first_left=False):
 if n<1:raise ValueError('nonshrinking affine width')
 data=certificate(n,L,s,g,gW)
 if decode_cert(U.F,data) is None:raise ValueError('invalid affine guard')
 G,H,J0,_=build(U.F,L,s,n,g);F=J0 if first_left else G
 if U.c is not None:return Evidence(F,c=append_cert(U.c,AFF_J if first_left else AFF_G,data))
 if U.w is not None:
  w=A.lift(U.F,data,U.w)
  return Evidence(F,w=w if first_left else mark(raw.unmark(w)[1:]))
 return Evidence(F)
