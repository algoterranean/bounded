"""Actual paid G2236 affine transversal rank-refutation leaf and witness lift."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2217_C2224/Z2219'))
import rado_core as G
from closure import Q,raw,mark,frames
from holonomy import unary,word,integer

def raw_network(m,sets):return mark(G.encode(m,sets)[0].raw())

def descriptor(m,sets,cert):
 S,U,coeffs=cert;r=len(U)
 E=b''.join(Q.frame(word(m,b)+b''.join(word(m,g) for g in D)) for b,D in sets)
 select=word(len(sets),sum(1<<i for i in S))
 span=b''.join(word(m,g) for g in U)
 coeff=b''.join(word(r,x) for x in coeffs)
 return b''.join(Q.frame(x) for x in (unary(m),E,select,span,coeff))

def checked_rado(p,N):
 try:
  if N<8:return None
  f=frames(p)
  if len(f)!=5 or any(b!=1 for b in f[0]):return None
  m=len(f[0])
  if m<1 or m>N:return None
  es=frames(f[1]);k=len(es)
  if not k or k*m>N or len(f[2])!=k:return None
  sets=[];n=0
  for dat in es:
   if len(dat)<m or len(dat)%m:return None
   d=len(dat)//m-1;n+=d
   if d>m or n>N:return None
   b=integer(dat[:m]);D=tuple(integer(dat[m*i:m*(i+1)]) for i in range(1,d+1))
   if G.rank(D)!=d:return None
   sets.append((b,D))
  S=tuple(i for i,b in enumerate(f[2]) if b)
  if not S or len(f[3])%m:return None
  r=len(f[3])//m
  if r>=len(S):return None
  U=tuple(integer(f[3][m*i:m*(i+1)]) for i in range(r))
  gs=G.span_gens(sets,S)
  if len(f[4])!=r*len(gs):return None
  coeffs=tuple(integer(f[4][r*i:r*(i+1)]) for i in range(len(gs)))
  if not G.verify(sets,(S,U,coeffs),m):return None
  F=raw_network(m,sets)
  if len(F)>N:return None
  return F
 except (ValueError,IndexError,TypeError,OverflowError,AssertionError):return None

def rado_evidence(m,sets,S):
 F=raw_network(m,sets)
 if S is None:return F,None
 cert=G.certificate(sets,S)
 p=descriptor(m,sets,cert)
 return F,p if checked_rado(p,len(F))==F else None

def rado_positive(m,sets,choices):
 # choices specify sparse actual zero/unit coefficient labels (0=base,
 # j+1=single supplied direction), no selection solver assumption.
 if len(sets)!=len(choices):raise ValueError('choice count')
 a=[]
 for (_,D),z in zip(sets,choices):
  if not 0<=z<=len(D):raise ValueError('not actual sparse representative')
  a.extend(int(z==j+1) for j in range(len(D)))
 c,ok=G.encode(m,sets);F=mark(c.raw());w=mark(c.assignment(tuple(a)))
 return F,w if Q.val(F,w) else None
