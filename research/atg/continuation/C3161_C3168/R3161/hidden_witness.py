"""Fixed native exhaustive witness search returning NO with work tape witness.
Width automatically paid by raw bit length, no per-generator state expansion.
Uses prior R3153 real token parser and binary carry. NOT polynomial runtime.
"""
from pathlib import Path
from itertools import product
from collections import deque
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3153_C3160/R3153'))
import poly_family as P
START=('start3161',);NO=P.NO
def step(s,a,w):
 op=s[0]
 if op=='start3161':
  return ('scan3161',),P.act(raw=2,move=2)
 if op=='scan3161':
  if a in (1,2):return s,P.act(raw=2,write=1,move=2)
  if a==3:return ('work3161',),P.act(move=0)
  return NO,P.act()
 if op=='work3161':
  if w==0:return ('raw3161',),P.act()
  return s,P.act(move=0)
 if op=='raw3161':
  if a==0:return ('trial',),P.act()
  return s,P.act(raw=0)
 t,ac=P.step(s,a,w,0)
 return (NO if t==P.YES else t),ac
def code(N):
 ss=[START];idx={START:0};todo=deque(ss)
 while todo:
  s=todo.popleft()
  for a,w in product(range(4),range(3)):
   t,_=step(s,a,w)
   if t!=NO and t not in idx:idx[t]=len(ss);ss.append(t);todo.append(t)
 q=len(ss);default=N.Row(q+1,(0,)*5+(1,)*6);rows=[default]*(q*N.SCAN_D)
 for s in ss:
  for a,w in product(range(4),range(3)):
   t,(rm,wr,wm)=step(s,a,w);dest=q+1 if t==NO else idx[t]
   rows[N.scan_index(idx[s],a,(w,0,0,0,0))]=N.Row(dest,(w if wr is None else wr,0,0,0,0,rm,wm,1,1,1,1))
 def bits(r):return bytes(N.bits(r.dest,N.width(q)))+bytes(z for a in r.actions for z in N.bits(a,2))
 rl=N.width(q)+22;E=bytearray(b'\x01'*q+b'\x00'+bits(default)*len(rows)+b'\x01')
 for i,r in enumerate(rows):
  if r!=default:E[q+1+i*rl:q+1+(i+1)*rl]=bits(r)
 return E,rows,q
def extract(Q,z,n):
 """Read ACTUAL old native packed terminal tape0. Guards/clipping based on
 explicit physical length; malformed candidate returns empty. No SAT search."""
 q=z.q;N=z.n;T=z.t
 if min(q,T)<1 or n<1 or n>T:return ()
 # Avoid oversized multiplication/table access on inconsistent records.
 if q>len(z.trace) or T>len(z.trace) or N>len(z.trace):return ()
 width=Q.N.width(q);row=q+2+N+2+15*(T+1)
 if len(z.trace)!=(q+2)*width+(T+1)*row+1:return ()
 offset=(q+2)*width+T*row+(q+2)+(N+2)+5*(T+1)
 w=[]
 for j in range(1,n+1):
  a=Q.val(z.trace[offset+2*j:offset+2*j+2])
  if a not in (1,2):return ()
  w.append(a-1)
 return tuple(w)
def dm(m):return m*(1<<((m+2).bit_length()**2))
def recover(d):
 lo=1;hi=d+1
 while lo<hi:
  mid=(lo+hi)//2
  # compare with clipped target using log sizes, avoids 2^huge
  v=dm(mid) if ((mid+2).bit_length()**2)<=d.bit_length()+1 else d+1
  if v<d:lo=mid+1
  else:hi=mid
 return lo if dm(lo)==d else None

def floor_degree(d):
    """Largest m with dm(m)<=d; 0 for finite initial exception."""
    lo,hi=0,d+1
    while lo+1<hi:
        mid=(lo+hi)//2
        if dm(mid)<=d:lo=mid
        else:hi=mid
    return lo
