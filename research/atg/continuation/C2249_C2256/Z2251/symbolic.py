"""Genuine shared-parameter polynomial-vector rank receipt, exact raw CNF."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2217_C2224/Z2219'))
import symbolic_core as G
from closure import Q,raw,mark,frames
from holonomy import unary,word,integer

def Uword(n):return unary(n)+b'\0'
def readu(w):
 i=0
 while i<len(w) and w[i]==1:i+=1
 if i==len(w):raise ValueError('missing unary')
 return i,w[i+1:]

def raw_network(h,m,Ps,ns):return mark(G.encode(h,m,Ps,ns,True,False)[0].raw())

def descriptor(h,m,Ps,ns,S,U,C):
 # Preserve actual original dict term order: affects literal gate IDs.
 F=b''.join(Q.frame(Uword(n)+b''.join(word(h,a)+word(n,b)+word(m,v) for (a,b),v in P.items())) for P,n in zip(Ps,ns))
 T=b''.join(Q.frame(b''.join(word(h,a)+word(m,v) for a,v in P.items())) for P in U)
 keys=sorted((i,b) for i in S for b in G.private_coeff(Ps[i]))
 if set(keys)!=set(C):raise ValueError('missing actual coefficient')
 L=b''.join(Q.frame(b''.join(Q.frame(Uword(j)+b''.join(word(h,a) for a in sorted(e))) for j,e in C[k])) for k in keys)
 return b''.join(Q.frame(w) for w in (unary(h),unary(m),F,word(len(Ps),sum(1<<i for i in S)),T,L))

def checked_symbolic(payload,N,return_data=False):
 try:
  if N<8:return None
  f=frames(payload)
  if len(f)!=6 or any(b!=1 for b in f[0]+f[1]):return None
  h,m=len(f[0]),len(f[1])
  if h<1 or m<1 or h>N or m>N or len(f[4])+len(f[5])>N*N:return None
  fs=frames(f[2]);k=len(fs)
  if not k or k*m>N or len(f[3])!=k:return None
  Ps=[];ns=[];n_sum=h;t_sum=0
  for dat in fs:
   n,w=readu(dat);n_sum+=n
   if n_sum>N:return None
   width=h+n+m
   if len(w)%width:return None
   t_sum+=len(w)//width
   if t_sum>N:return None
   P={}
   for o in range(0,len(w),width):
    a=integer(w[o:o+h]);b=integer(w[o+h:o+h+n]);v=integer(w[o+h+n:o+width])
    if not v or (a,b) in P:return None
    P[a,b]=v
   Ps.append(P);ns.append(n)
  S=tuple(i for i,b in enumerate(f[3]) if b)
  Ufs=frames(f[4])
  if not S or len(Ufs)>=len(S):return None
  U=[]
  for w in Ufs:
   width=h+m
   if len(w)%width:return None
   P={}
   for o in range(0,len(w),width):
    a=integer(w[o:o+h]);v=integer(w[o+h:o+width])
    if not v or a in P:return None
    P[a]=v
   U.append(P)
  keys=sorted((i,b) for i in S for b in G.private_coeff(Ps[i]))
  cf=frames(f[5])
  if len(cf)!=len(keys):return None
  C={}
  for key,dat in zip(keys,cf):
   vs=[];seen=set()
   for item in frames(dat):
    j,w=readu(item)
    if j>=len(U) or j in seen or len(w)%h or not w:return None
    seen.add(j)
    ss=[integer(w[o:o+h]) for o in range(0,len(w),h)]
    if len(set(ss))!=len(ss):return None
    vs.append((j,frozenset(ss)))
   C[key]=vs
  if not G.verify_symbolic(Ps,S,U,C,h,m):return None
  # One shared u block ONLY. No alternate independent or mixed-gadget branch.
  F=raw_network(h,m,Ps,ns)
  if len(F)>N:return None
  return (F,h,m,Ps,ns,S,U,C) if return_data else F
 except (ValueError,IndexError,TypeError,AssertionError,OverflowError):return None

def symbolic_evidence(h,m,Ps,ns,S,U,C):
 F=raw_network(h,m,Ps,ns)
 try:p=descriptor(h,m,Ps,ns,S,U,C)
 except (ValueError,IndexError,TypeError):return F,None
 return F,p if checked_symbolic(p,len(F))==F else None
