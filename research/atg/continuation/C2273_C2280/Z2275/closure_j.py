"""Z2211 exact raw closure, with absolute HOL leaf and explicit shared CASE."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2209_C2216/Z2211'))
sys.path.insert(0,str(BASE/'C2217_C2224/Z2219'))
from closure import *
import closure as C
from holonomy import checked_descriptor,decide_network
sys.path.insert(0,str(BASE/'C2225_C2232/Z2227'))
from nonlinear import checked_nonlinear, decide_nonlinear
sys.path.insert(0,str(BASE/'C2233_C2240/Z2235'))
from polynomial import checked_pc, pc_evidence
sys.path.insert(0,str(BASE/'C2241_C2248/Z2243'))
from rado import checked_rado, rado_evidence, rado_positive
sys.path.insert(0,str(BASE/'C2249_C2256/Z2251'))
from symbolic import checked_symbolic, symbolic_evidence
sys.path.insert(0,str(BASE/'C2257_C2264/Z2259'))
from cartesian import checked_cart, project_cart, cart_evidence
sys.path.insert(0,str(BASE/'C2265_C2272/Z2267'))
from bank import checked_bank, checked_projection, project_bank, projection_evidence, read_index, index_bits
from joint import checked_joint, project_joint, joint_evidence
HOL,CASE,NLG,PC,RADO,PREFIX,SYM,CART,BANK,JOINT=9,10,11,12,13,14,15,16,17,18

def caseF(k,Fs):
 if k<1 or k>len(Fs).bit_length() or (1<<k)!=len(Fs):raise ValueError('paid case arity')
 widths=[width(F) for F in Fs];h=k+max(widths)
 out=[((i,0),(i,1)) for i in range(k)]
 for sigma,F in enumerate(Fs):
  guard=tuple((i,1-((sigma>>i)&1)) for i in range(k))
  # A separate tautological paid marker for EACH branch, even empty CNF.
  out.append(guard+((h,0),(h,1)))
  out.extend(guard+c for c in shift(parsed(F),k))
 return enc(out)

def record(tag,payload=b''):
 if tag in (BANK,JOINT):return Q.frame(bytes((1,1,1,1,0,0))+bytes(payload))
 if tag==CART:return Q.frame(bytes((1,1,1,1,0))+bytes(payload))
 if not 0<=tag<=15:raise ValueError('bad tag')
 return Q.frame(bytes((tag>>j)&1 for j in range(4))+bytes(payload))

def parse_tree(bank,F,c):
 if len(c)>(len(F)+2)**6 or parsed(F) is None or not A.binary(c):return None
 B=checked_bank(bank)
 if B is None:return None
 anchors=B[-1];anchor=anchors[0]
 data=raw.unmark(c)
 if data is None:return None
 S=[];N=len(F)
 try:
  for rawrec in frames(data):
   if len(rawrec)<4:return None
   tag=sum(b<<j for j,b in enumerate(rawrec[:4]));p=rawrec[4:]
   if tag==ANCHOR:
    if len(p)>N*N:return None
    i=read_index(p)
    if i>=len(anchors):return None
    node=Node(anchors[i],True,tag,(),p,i)
   elif tag==FALSE:
    if p:return None
    node=Node(enc(((),)),True,tag,())
   elif tag==RAW:
    if parsed(p) is None:return None
    node=Node(p,False,tag,())
   elif tag==HOL:
    d=checked_descriptor(p,N)
    if d is None:return None
    node=Node(d[-1],True,tag,(),p)
   elif tag==NLG:
    d=checked_nonlinear(p,N)
    if d is None:return None
    node=Node(d[-1],True,tag,(),p)
   elif tag==PC:
    d=checked_pc(p,N)
    if d is None:return None
    node=Node(d,True,tag,(),p)
   elif tag==RADO:
    f=checked_rado(p,N)
    if f is None:return None
    node=Node(f,True,tag,(),p)
   elif tag==SYM:
    if p[:2]==b'\0\0':
     arity=len(frames(p[2:]))
     if arity==5:d=checked_projection(B,p[2:],N);t=BANK
     elif arity==6:d=checked_joint(B,p[2:],N);t=JOINT
     else:return None
     if d is None:return None
     node=Node(d[0],True,t,(),p[2:],d[1])
    elif p[:1]==b'\0':
     d=checked_cart(anchor,p[1:],N)
     if d is None:return None
     node=Node(d[0],True,CART,(),p[1:],d[1])
    else:
     f=checked_symbolic(p,N)
     if f is None:return None
     node=Node(f,True,tag,(),p)
   elif tag==PREFIX:
    if not S:return None
    u=S.pop();f=prefixF(u.F,p)
    node=Node(f,u.neg,tag,(u,),p)
   elif tag in (AND,OR):
    if p or len(S)<2:return None
    v=S.pop();u=S.pop()
    neg=(u.neg or v.neg) if tag==AND else (u.neg and v.neg)
    f=andF(u.F,v.F) if tag==AND else orF(u.F,v.F)
    node=Node(f,neg,tag,(u,v))
   elif tag==CASE:
    if not p or any(b!=1 for b in p):return None
    k=len(p)
    # Check arity against the actually already parsed stack before 2^k.
    if k>len(S).bit_length():return None
    r=1<<k
    if r>len(S) or r>N:return None
    kids=tuple(S[-r:]);del S[-r:]
    f=caseF(k,tuple(u.F for u in kids))
    node=Node(f,all(u.neg for u in kids),tag,kids,p)
   elif tag in (J,PIN,AFF_G,AFF_J):
    if not S:return None
    u=S.pop();layout=None
    if tag==J:
     if p:return None
     f=jF(u.F)
    elif tag==PIN:f=pinF(u.F,parse_pins(p))
    else:
     d=decode_cert(UF:=u.F,p)
     if d is None:return None
     n,L,s,g,gW=d
     if n<1:return None
     G,H,J0,layout=build(UF,L,s,n,g)
     f=G if tag==AFF_G else J0
    node=Node(f,u.neg,tag,(u,),p,layout)
   else:return None
   if len(node.F)>N:return None
   S.append(node)
  if len(S)!=1 or S[0].F!=F or not S[0].neg:return None
  return S[0],B
 except (ValueError,IndexError,OverflowError,TypeError):return None

def verify(bank,F,c):return parse_tree(bank,F,c) is not None

def project(bank,F,c,w):
 parsed_tree=parse_tree(bank,F,c)
 if parsed_tree is None or not Q.val(F,w):return None
 node,B=parsed_tree;anchors=B[-1];anchor=anchors[0]
 while True:
  if node.tag==ANCHOR:return (node.layout,w) if Q.val(anchors[node.layout],w) else None
  if node.tag==BANK:return project_bank(node.F,node.layout,w)
  if node.tag==JOINT:return project_joint(node.F,node.layout,w)
  if node.tag==CART:
   z=project_cart(anchor,node.F,node.layout,w)
   return (0,z) if z and Q.val(anchor,z) else None
  if node.tag in (FALSE,RAW,HOL,NLG,PC,RADO,SYM):return None
  b=raw.unmark(w)
  if b is None:return None
  if node.tag==AND:
   u,v=node.args;x=width(u.F);y=width(v.F)
   if u.neg:node=u;w=mark(b[:x])
   else:node=v;w=mark(b[x:x+y])
  elif node.tag==OR:
   u,v=node.args;x=width(u.F)
   if b[0]==0:node=u;w=mark(b[1:1+x])
   else:node=v;w=mark(b[1+x:])
  elif node.tag==CASE:
   k=len(node.payload);sigma=sum(b[i]<<i for i in range(k))
   node=node.args[sigma];w=mark(b[k:k+width(node.F)])
  elif node.tag==PREFIX:
   node=node.args[0];w=mark(b[:width(node.F)])
  elif node.tag==J:node=node.args[0];w=mark(b[1:])
  elif node.tag==PIN:node=node.args[0]
  elif node.tag in (AFF_G,AFF_J):
   off=int(node.tag==AFF_J)
   w=mark(tuple(b[i+off] for i in node.layout.outputs));node=node.args[0]
  else:return None
  if not Q.val(node.F,w):return None

def holE(m,v,edges):
 F,w,d=decide_network(m,v,edges)
 return Evidence(F,w=w,c=None if d is None else cert(record(HOL,d)))

def caseE(k,Es):
 F=caseF(k,tuple(U.F for U in Es))
 for i,U in enumerate(Es):
  if U.w is not None:
   data=raw.unmark(U.w);pad=width(F)-k-len(data)
   return Evidence(F,w=mark(tuple((i>>j)&1 for j in range(k))+data+(0,)*pad))
 if all(U.c is not None for U in Es):
  c=mark(b''.join(bytes(raw.unmark(U.c)) for U in Es)+record(CASE,bytes([1])*k))
  return Evidence(F,c=c)
 return Evidence(F)

def nonlinearE(m,v,edges,chosen=None):
 F,w,d=decide_nonlinear(m,v,edges,chosen)
 return Evidence(F,w=w,c=None if d is None else cert(record(NLG,d)))

def pcE(m,v,E,ops,status=None):
 F,d=pc_evidence(m,v,E,ops,status)
 return Evidence(F,c=None if d is None else cert(record(PC,d)))

def prefixF(F,G):
 if parsed(F) is None or parsed(G) is None or not parsed(G):raise ValueError('nonempty legal suffix required')
 data=raw.unmark(F)+raw.unmark(G)
 H=mark(data)
 if parsed(H)!=parsed(F)+parsed(G):raise ValueError('clause-aligned raw concatenation required')
 return H

def prefixE(U,G):
 F=prefixF(U.F,G)
 if U.c is None:return Evidence(F)
 return Evidence(F,c=mark(bytes(raw.unmark(U.c))+record(PREFIX,G)))

def radoE(m,sets,S=None,choices=None):
 if choices is not None:
  F,w=rado_positive(m,sets,choices)
  return Evidence(F,w=w)
 F,d=rado_evidence(m,sets,S)
 return Evidence(F,c=None if d is None else cert(record(RADO,d)))

def symbolicE(h,m,Ps,ns,S,U,coords):
 F,d=symbolic_evidence(h,m,Ps,ns,S,U,coords)
 return Evidence(F,c=None if d is None else cert(record(SYM,d)))

def cartE(b,w,d,c,S,gates,out):
 F,anchor,p=cart_evidence(b,w,d,c,S,gates,out)
 return anchor,Evidence(F,c=None if p is None else cert(record(CART,p)))

def bankE(bank,i,d,c,S,slots):
 F,p=projection_evidence(bank,i,d,c,S,slots)
 return Evidence(F,c=None if p is None else cert(record(BANK,p)))

def bankAnchorE(bank,i):
 B=checked_bank(bank)
 if B is None or not 0<=i<len(B[-1]):raise ValueError('invalid bank index')
 return Evidence(B[-1][i],c=cert(record(ANCHOR,index_bits(i))))

def jointE(bank,i,sources,slots):
 F,p=joint_evidence(bank,i,sources,slots)
 return Evidence(F,c=None if p is None else cert(record(JOINT,p)))
