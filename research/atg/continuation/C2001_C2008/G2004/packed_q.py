"""Exact old PaperI.Native packed decision trace and capped clock fields.
Physical records from actual pinned C1201 row execution; no sparse replacement.
Outer Q fields kept as typed tuple, not fictional concatenated codec.
"""
from pathlib import Path
import importlib.util,sys
from dataclasses import dataclass
HERE=Path(__file__).resolve().parent
p=HERE.parents[1]/'C1201/native_wrapper1130.py'
sp=importlib.util.spec_from_file_location('native_wrapper1130',p);N=importlib.util.module_from_spec(sp);sys.modules[sp.name]=N;sp.loader.exec_module(N)
def mark(raw):return bytearray(raw)+b'\x01'
def unmark(w):
 if not w or w[-1]!=1 or any(x not in (0,1) for x in w):return None
 return w[:-1]
def hot(n,i):
 assert 0<=i<n
 w=bytearray(n);w[i]=1;return w
def unhot(w):
 if w.count(1)!=1 or w.count(0)!=len(w)-1:return None
 return w.index(1)
def be(x,k):return bytearray(N.bits(x,k))
def val(w):
 v=0
 for b in w:v=2*v+b
 return v
def shape(q,n,T):return (q+2)*N.width(q)+(T+1)*(q+2+n+2+15*(T+1))+1
def snap(M):
 return M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,v) for i,v in z.items() if v)) for z in M.tapes)
def step(pre,rr,F):
 t,s,h,H,C=pre;ac=rr.actions
 nh=min(len(F)+1,max(0,h+ac[5]-1))
 hh=tuple(max(0,H[j]+ac[6+j]-1) for j in range(5));cc=[]
 for j in range(5):
  d=dict(C[j]);d[H[j]]=ac[j];cc.append(tuple(sorted((i,x) for i,x in d.items() if x)))
 return t+1,rr.dest,nh,hh,tuple(cc)
def pack(E,F,rows):
 q=E.index(0);n=len(F);T=len(rows)-1
 assert q>=1 and T>=1 and rows[-1][1] in (q,q+1)
 out=bytearray()
 for i in range(q+2):out.extend(be(i,N.width(q)))
 for i,(t,s,h,H,C) in enumerate(rows):
  assert i==t and len(H)==len(C)==5 and all(0<=x<=T for x in H)
  assert 0<=s<q if t<T else s in (q,q+1)
  out.extend(hot(q+2,s));out.extend(hot(n+2,h))
  for h0 in H:out.extend(hot(T+1,h0))
  for c in C:
   d=dict(c);assert all(0<=j<=T and v in (1,2) for j,v in d.items())
   for j in range(T+1):out.extend(be(d.get(j,0),2))
 out.append(1);assert len(out)==shape(q,n,T)
 return out
def check_trace(E,Fm,T,W,yes,parsed=None):
 # Exact valid marked decision trace + live flags. Length gate before
 # allocation/decode even on a dishonest claimed horizon.
 F=unmark(Fm)
 if F is None or T<1:return False
 # Caller can pass independently parsed same E only as a running cache.
 if parsed is None:parsed=N.parse(E,5)
 if parsed is None:return False
 q,rows=parsed;n=len(F)
 if len(W)!=shape(q,n,T) or W[-1]!=1:return False
 pos=0
 def take(k):
  nonlocal pos
  z=W[pos:pos+k];pos+=k;return z
 for i in range(q+2):
  if take(N.width(q))!=be(i,N.width(q)):return False
 prev=None
 for t in range(T+1):
  s=unhot(take(q+2));h=unhot(take(n+2));H=tuple(unhot(take(T+1)) for _ in range(5))
  if s is None or h is None or None in H:return False
  C=[]
  for k in range(5):
   cs=[]
   for j in range(T+1):
    b=take(2)
    if len(b)!=2 or any(x not in (0,1) for x in b) or b==b'\x01\x01':return False
    v=val(b)
    if v:cs.append((j,v))
   C.append(tuple(cs))
  row=t,s,h,H,tuple(C)
  if t==0:
   if row!=(0,0,0,(0,)*5,((),)*5):return False
  else:
   _,ss,hh,HH,CC=prev
   if ss>=q:return False
   w=tuple(dict(CC[k]).get(HH[k],0) for k in range(5))
   rr=rows[N.scan_index(ss,N.read_input(F,hh),w)]
   if step(prev,rr,F)!=row:return False
  if t<T and s>=q:return False
  if t==T and s!=(q if yes else q+1):return False
  prev=row
 return pos==len(W)-1
def pack_clock(n,T,d):
 assert T>=1 and d>=1
 v=1;W=bytearray(hot(T+1,v))
 for _ in range(d):
  v=min(T,(n+2)*v);W.extend(hot(T+1,v))
 assert v==T
 W.append(1);return W
def check_clock(n,T,d,W):
 if T<1 or d<1 or len(W)!=(d+1)*(T+1)+1 or W[-1]!=1:return False
 v=1
 for i in range(d+1):
  z=unhot(W[i*(T+1):(i+1)*(T+1)])
  if z!=v:return False
  v=min(T,(n+2)*v)
 return z==T
@dataclass
class Certificate:
 q:int;b:int;n:int;t:int;d:int;yes:bool;trace:bytearray;clock:bytearray;assignment:bytearray
def build(E,F,rows,d,assignment=None):
 q=E.index(0);T=len(rows)-1;yes=rows[-1][1]==q
 return Certificate(q,N.width(q),len(F),T,d,yes,pack(E,F,rows),pack_clock(len(F),T,d),mark(assignment or ()))
def check_q(E,Fm,u,challenge,rec,parsed=None):
 # Marked-input branch of old Q; no invented encompassing tuple serialization.
 F=unmark(Fm)
 degree=unmark(u)
 if F is None or degree is None or len(degree)!=rec.d or not degree or any(x!=1 for x in degree):return False
 if parsed is None:parsed=N.parse(E,5)
 if parsed is None:return False
 q,_=parsed
 if (rec.q,rec.b,rec.n)!=(q,N.width(q),len(F)):return False
 if not check_trace(E,Fm,rec.t,rec.trace,rec.yes,parsed):return False
 if not check_clock(len(F),rec.t,rec.d,rec.clock):return False
 W=unmark(rec.assignment if rec.yes else challenge)
 return (W is not None and N.raw_verify(F,W)) if rec.yes else (W is None or not N.raw_verify(F,W))
