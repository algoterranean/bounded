"""Actual 5-tape native wrapper, virtual translated raw + work4 share block tape.
The caller supplies a concrete loader; this version identity/prefix streaming.
No host interpretation of target transition at execution: transitions compiled
from literal target table into literal native rows."""
from itertools import product
from functools import lru_cache
YES='YES';NO='NO'
KEEP=1;LEFT=0;RIGHT=2
def b(x):return 1+x
def record(a,fh=0,wh=0):return (b(a>>1),b(a&1),b(fh),1,1,b(wh))
class Wrapper:
 def __init__(self,N,target,prefix=()):
  self.N=N;self.target=target;self.prefix=tuple(prefix)
  self.oldq,self.old=N.parse(target,5)
  assert self.oldq>0 and all(x in (0,1)for x in prefix)
  self.start=('start',)
  states=[self.start];seen={self.start:0}
  for s in states:
   if s[0]=='launch':
    scans=((0,)+w for w in product(range(3),repeat=5))
   elif s[0]=='readraw':scans=((a,0,0,0,0,0)for a in range(4))
   else:scans=((0,0,0,0,0,b)for b in range(3))
   for z in scans:
    t,*_=self.step(s,z[0],tuple(z[1:]))
    if isinstance(t,tuple) and t not in seen:seen[t]=len(states);states.append(t)
  self.states=states;self.index=seen;self.q=len(states)
 def step(self,s,a,w):
  op=s[0];v=w[4];wr=list(w);mv=[1]*5;im=1
  def res(t,wr4=None,m4=1,im0=1):
   if wr4 is not None:wr[4]=wr4
   mv[4]=m4
   return t,tuple(wr)+tuple([im0]+mv)
  def rewind(t):return res(('rew',t),m4=1)
  def startscan(z):return ('scan',z,0,-1,-1,0)
  def afterinit(j):
   return ('prefix',j) if j<len(self.prefix) else ('readraw',)
  if op=='start':
   # physical tape5 left blank marker, write first virtual record at cell1
   return res(('load',0,1,1,0,('afterleft',)),m4=2,im0=2)
  if op=='load':
   _,raw,fh,wh,p,nxt=s;W=record(raw,fh,wh)
   return res(('load',raw,fh,wh,p+1,nxt)if p<5 else nxt,W[p],2)
  if op=='afterleft':return res(afterinit(0))
  if op=='prefix':
   j=s[1];return res(('load',1+self.prefix[j],0,0,0,('afterprefix',j+1)))
  if op=='afterprefix':return res(afterinit(s[1]))
  if op=='readraw':
   if a==0:return res(NO)
   return res(('load',a,0,0,0,('afterraw',a)))
  if op=='afterraw':
   return res(('rew',startscan(0)),m4=0)if s[1]==3 else res(('readraw',),im0=2)
  if op=='rew':
   return res(s,m4=0)if v else res(s[1],m4=2)
  if op=='scan':
   _,z,p,fa,fw,tmp=s
   if not v:return res(NO)
   bit=v-1
   if p in (0,3):tmp=bit
   elif p in (1,4):tmp=2*tmp+bit
   elif p==2 and bit:fa=tmp
   elif p==5 and bit:fw=tmp
   if p==5:
    if fa>=0 and fw>=0:return res(('launch',z,fa,fw))if fw<3 else res(NO)
    return res(('scan',z,0,fa,fw,0),m4=2)
   return res(('scan',z,p+1,fa,fw,tmp),m4=2)
  if op=='launch':
   _,z,ar,wt=s
   rr=self.old[self.N.scan_index(z,ar,tuple(w[:4])+(wt,))]
   acts=rr.actions;dest=rr.dest
   for j in range(4):wr[j]=acts[j];mv[j]=acts[6+j]
   rm=acts[5]
   if (ar==0 and rm==0)or(ar==3 and rm==2):rm=1
   upd=(dest,rm,acts[4],acts[10])
   # Actual tape0..3 update happens only once per simulated target step.
   return rewind(('findraw',upd,0)if rm!=1 else ('findwork',upd,0,True))
  if op=='findraw':
   _,upd,p=s
   if not v:return res(NO)
   if p==2 and v==2:
    rm=upd[1]
    return res(('rawshift',upd,5),1,rm)
   return res(('findraw',upd,(p+1)%6),m4=2)
  if op=='rawshift':
   _,upd,left=s
   if left:return res(('rawshift',upd,left-1),m4=upd[1])
   return res(('rawdone',upd),2)
  if op=='rawdone':return rewind(('findwork',s[1],0,True))
  if op=='findwork':
   _,upd,p,first=s
   if not v:return res(NO)
   if p==5 and v==2:
    d,rm,ww,wm=upd
    if first and wm==0:upd=(d,rm,ww,1)
    return res(('worklow',upd),m4=0)
   return res(('findwork',upd,(p+1)%6,first and p<5),m4=2)
  if op=='worklow':
   upd=s[1];return res(('workhigh',upd),b(upd[2]&1),0)
  if op=='workhigh':
   upd=s[1];return res(('workflag1',upd),b(upd[2]>>1),2)
  if op=='workflag1':return res(('workflag2',s[1]),m4=2)
  if op=='workflag2':
   upd=s[1];wm=upd[3]
   if wm==1:return res(('finish',upd[0]))
   return res(('workshift',upd,5),1,wm)
  if op=='workshift':
   _,upd,left=s
   if left:return res(('workshift',upd,left-1),m4=upd[3])
   if v:return res(('finish',upd[0]),2)
   # blank new block (right only), fill from flag offset5 back to offset0
   return res(('extend',upd,4),2,0)
  if op=='extend':
   _,upd,p=s;nxt=('extend',upd,p-1)if p else ('finish',upd[0])
   return res(nxt,(2,2,1,1,1)[p],0)
  if op=='finish':
   d=s[1]
   if d==self.oldq:return res(YES)
   if d==self.oldq+1:return res(NO)
   return rewind(startscan(d))
  raise ValueError(s)
 def row(self,s,a,w):
  d,acts=self.step(self.states[s],a,w)
  dest=self.q if d==YES else self.q+1 if d==NO else self.index[d]
  return self.N.Row(dest,acts)
 def raw(self):
  N=self.N;q=self.q;rl=N.width(q)+22
  E=bytearray(b'\x01'*q+b'\x00');cache={}
  for i,s in enumerate(self.states):
   rs=[]
   for a in range(4):
    for w in product(range(3),repeat=5):
      r=self.row(i,a,w)
      k=(r.dest,r.actions)
      if k not in cache:cache[k]=bytes(N.bits(r.dest,N.width(q)))+bytes(b0 for x in r.actions for b0 in N.bits(x,2))
      rs.append(cache[k])
   E.extend(b''.join(rs))
  E.append(1)
  return E
class DenseRows:
 def __init__(self,N,E,q):self.N=N;self.E=E;self.q=q;self.b=N.width(q);self.r=self.b+22
 def __len__(self):return self.q*self.N.SCAN_D
 def __getitem__(self,j):
  p=self.q+1+self.r*j;v=self.E[p:p+self.r];b=self.b
  d=0
  for x in v[:b]:d=2*d+x
  return self.N.Row(d,tuple(2*v[b+2*i]+v[b+2*i+1]for i in range(11)))

def transport(Q,W,EE,rr,F,target_record,degree):
    """Forward complete actual history from given paid target record.
    Wrapper reduction loader is prefix/identity; witness value deliberately
    supplied separately by exact relation-specific translator in general.
    """
    T=W.prefix+tuple(F);N=W.N;t=target_record.t
    if not Q.check_trace(W.target,Q.mark(T),t,target_record.trace,target_record.yes,(W.oldq,W.old)):return None
    if not Q.check_clock(len(T),t,target_record.d,target_record.clock):return None
    # Concrete physical loader+step bound. Uses actual input/elapsed paid
    # lengths, never computes unbounded nominal exponent.
    budget=100*(len(T)+t+3)*(t+1)
    M=N.Machine(F,5,W.q,lambda s,a,w:rr[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    while M.s<W.q and M.t<budget:M.step();H.append(Q.snap(M))
    if M.s<W.q or (M.s==W.q)!=target_record.yes:return None
    result=Q.build(EE,F,H,degree,None)
    assert Q.check_trace(EE,Q.mark(F),result.t,result.trace,result.yes,(W.q,rr))
    assert Q.check_clock(len(F),result.t,degree,result.clock)
    return result,H
