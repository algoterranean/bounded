"""Actual D1994 compiled backend macrostate invariants and supplied
native target record replay with both packed head directions/clamps."""
from pathlib import Path
import sys,hashlib,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2153_C2160/G2156'))
from record_transfer import *
# All five tapes physically exercised; input both wall clamps and moves,
# packed virtual heads hit origin, advance, reverse, and stay.
def target():
 q=4
 actions=[
  (1,2,1,2,1,0,0,2,2,0,1),
  (2,1,2,1,2,2,2,0,0,2,2),
  (2,0,0,2,1,2,2,2,2,1,0),
  (0,2,2,1,0,0,0,1,0,2,1)]
 rows=tuple(N.Row(s+1,actions[s]) for s in range(q) for _ in SCANS)
 return N.serialize(rows,q,5),q,rows

def packed_image(z):
 s,h,H,C=z
 L=1 # caller derives actual L from macro index
 return H,C

def assert_pack(M,z,L):
 _,h,H,C=z
 assert M.head[0]==2*h and M.head[1]==0
 P=M.tapes[1]
 for i in range(L):
  assert P.get(5*i)==(2 if i==0 else 1)
  for t in (0,1):
   assert P.get(5*i+1+2*t,0)==dict(C[t]).get(i,0)
   assert P.get(5*i+2+2*t)==(2 if H[t]==i else 1)
 assert all(not v for j,v in P.items() if j>=5*L)
 for t in (2,3,4):
  assert M.head[t]==H[t] and tuple(sorted((i,x) for i,x in M.tapes[t].items() if x))==C[t]

def assert_append(P,z,L):
 _,h,H,C=z
 for i in range(L):
  assert P.get(5*i)==(2 if i==0 else 1)
  for t in (0,1):
   assert P.get(5*i+1+2*t,0)==dict(C[t]).get(i,0)
   assert P.get(5*i+2+2*t)==(2 if H[t]==i else 1)
 assert tuple(P.get(5*L+i,0) for i in range(5))==(1,0,1,0,1)

def replay(C,F,K,rec,keep=False):
 old=decode_trace(C._targetE,K,rec)
 assert Q.check_q(C._targetE,Q.mark(K),Q.mark((1,)*rec.d),bytearray(),rec)
 M=N.Machine(F,5,C.q,C.literal_row);hist=[Q.snap(M)] if keep else None
 k=0;cut=None;prev=None;counts={};max_ratio=0;bounds=[]
 while M.s<C.q:
  st=C.states[M.s];tag=st[0]
  if cut is not None:counts[tag]=counts.get(tag,0)+1
  if tag=='read1':
   if cut is None:cut=M.t
   else:
    dt=M.t-prev;bounds.append(dt);assert dt<=100*(k+1)
   prev=M.t
   assert virtual(M,st[1])==old[k];assert_pack(M,old[k],k+1)
   k+=1
  if cut is not None:
   z=old[k-1];L=k;_,h,H,C0=z
   P=M.tapes[1]
   # Independent check of read/gather event and actual transition row.
   if tag=='gh':
    _,s,aa,x,y=st
    assert s==z[0] and aa==N.read_input(K,h)
    pos=M.head[1]
    assert pos%5==0 and pos<=5*L
    # A gathered tape head is found precisely when its block is earlier.
    for t,b in enumerate((x,y)):
      assert b==(dict(C0[t]).get(H[t],0) if H[t]<pos//5 else -1)
    if pos==5*L:
      assert P.get(pos,0)==0 and x>=0 and y>=0
      oldr=C.erows[N.scan_index(s,aa,(x,y,*[dict(C0[t]).get(H[t],0) for t in (2,3,4)]))]
      ac=oldr.actions;imv=1 if (aa==0 and ac[5]==0) or (aa==3 and ac[5]==2) else ac[5]
      expected=('append',1,imv,(oldr.dest,ac[0],ac[1],ac[6],ac[7]))
      rr=C.literal_row(M.s,N.read_input(F,M.h),tuple(t.get(j,0) for t,j in zip(M.tapes,M.head)))
      assert C.states[rr.dest]==expected
      assert rr.actions==(M.tapes[0].get(M.head[0],0),1,ac[2],ac[3],ac[4],1,imv,2,ac[8],ac[9],ac[10])
   elif tag=='rew' and st[1][0]=='seek' and st[1][2]==0:
    # Just after block append, before first packed virtual write.
    assert_append(P,z,L)
   elif tag=='write':
    _,data,j,orig=st
    assert M.head[1]==5*H[j]+1+2*j
    assert orig==(H[j]==0)
   elif tag=='moveflag':
    _,data,j,orig=st
    assert M.head[1]==5*H[j]+2+2*j and P.get(M.head[1])==2
    assert P.get(M.head[1]-1,0)==data[1+j]
    assert orig==(H[j]==0)
   elif tag=='markdest':
    _,j,rew=st
    assert M.head[1]==5*old[k][2][j]+2+2*j
    assert P.get(M.head[1])==1
  rr=C.literal_row(M.s,N.read_input(F,M.h),tuple(t.get(j,0) for t,j in zip(M.tapes,M.head)))
  if keep:expected=Q.step(hist[-1],rr,F)
  M.step()
  if keep:
   z=Q.snap(M);assert z==expected;hist.append(z)
  assert M.t<1000000
 dt=M.t-prev;bounds.append(dt);assert dt<=100*(k+1)
 assert k==len(old)-1 and M.s==C.q
 assert virtual(M,C.eq)==old[-1];assert_pack(M,old[-1],k+1)
 return M.t,cut,bounds,counts,hist

if __name__=='__main__':
 P,pq=compile_actual();E,q,rows=target();C=CanonPipeline(P,pq,E);wire=C.compile();C._targetE=E
 print('literal macro wrapper states',C.q,'bits',len(wire),'SHA256',hashlib.sha256(wire).hexdigest(),flush=True)
 for n,Cn in enumerate(((),(((0,1),),),(((0,1),(0,0)),))):
  F=N.encode_formula(Cn);K,names=spec(Cn)
  T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);hist=[Q.snap(T)]
  while T.s<q:T.step();hist.append(Q.snap(T))
  v=tuple(1 for _ in range(len(names)))
  assert N.raw_verify(K,v)
  old=Q.build(E,K,hist,2,v)
  m,cut,bounds,counts,newhist=replay(C,F,K,old,keep=(n==0))
  print('macro fixture F/K',len(F),len(K),'target steps',T.t,'wrapper steps',m,'cut',cut,'per target macro ticks',bounds,'phase counts',counts,flush=True)
  if n==0:
   # Full supplied old Q and new wrapper Q for tiny actual multi-step target.
   d=1;vv=min(m,len(F)+2)
   while vv<m:d+=1;vv=min(m,vv*(len(F)+2))
   new=Q.build(wire,F,newhist,d,())
   assert Q.check_q(wire,Q.mark(F),Q.mark((1,)*d),bytearray(),new)
   print('actual supplied old/new Q accepted multi-step YES','degrees',old.d,new.d,'traces',len(old.trace),len(new.trace),'clock',len(new.clock),flush=True)
