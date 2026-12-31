import sys,itertools
sys.path.insert(0,'research/atg/continuation/C1201')
import native_wrapper1130 as N
from itertools import product
def symbol(st,a,w,h):
 W=list(w);V=[1]*5;im=1
 def ret(d):return d,tuple(W)+(im,)+tuple(V)
 k=st[0]
 if k=='start':W[0]=2;V[0]=2;V[4]=0;return ret(('skip1',))
 if k=='skip1':V[4]=0;return ret(('skip2',))
 if k=='skip2':
  if w[4]==2:return ret(('copy',))
  V[4]=0;return ret(('copy',))
 if k=='copy':
  if w[4]==2:W[0]=2;V[0]=0;V[4]=2;return ret(('rew0',))
  W[0]=1;V[0]=2;V[4]=0;return ret(st)
 if k=='rew0':
  if w[0]==2:V[0]=2;return ret(('restore4',))
  V[0]=0;return ret(st)
 if k=='restore4':
  if w[4]==2:return ret(('mstart',))
  V[4]=2;return ret(st)
 if k=='mstart':W[1]=2;V[1]=2;return ret(('mone',))
 if k=='mone':W[1]=1;V[1]=2;return ret(('mtwo',))
 if k=='mtwo':W[1]=1;V[1]=2;im=2;return ret(('measure',))
 if k=='measure':
  if a==3:W[1]=2;V[1]=0;im=0;return ret(('rewinput',))
  W[1]=1;V[1]=2;im=2;return ret(st)
 if k=='rewinput':
  if a==0:return ret(('rewbase',))
  im=0;return ret(st)
 if k=='rewbase':
  if w[1]==2:V[1]=2;return ret(('round',0))
  V[1]=0;return ret(st)
 if k in ('round','divide','blockback','partialback','wipe','rewdest','final'):
  j=st[1];s=0 if j%2==0 else 2;d=2 if s==0 else 0
  if k=='round':W[d]=2;V[d]=2;return ret(('divide',j))
  if k=='divide':
   if w[1]==2:W[d]=1;V[d]=2;V[1]=0;return ret(('blockback',j))
   if w[s]==2:W[d]=2;V[d]=0;V[1]=0;return ret(('partialback',j))
   V[s]=2;V[1]=2;return ret(st)
  if k=='blockback':
   if w[1]==2:V[1]=2;return ret(('divide',j))
   V[1]=0;return ret(st)
  if k=='partialback':
   if w[1]==2:V[1]=2;W[s]=0;V[s]=0;return ret(('wipe',j))
   V[1]=0;return ret(st)
  if k=='wipe':
   if w[s]==2:W[s]=0;return ret(('rewdest',j))
   W[s]=0;V[s]=0;return ret(st)
  if k=='rewdest':
   if w[d]==2:V[d]=2;return ret(('final',j) if j+1==h else ('round',j+1))
   V[d]=0;return ret(st)
  if k=='final':
   if w[d]!=2:return ret(N.NO)
   W[d]=0;V[d]=0;return ret(('wipefinal',d))
 if k=='wipefinal':W[st[1]]=0;return ret(('basewipe',))
 if k=='basewipe':
  if w[1]==2:W[1]=0;V[1]=0;return ret(('baseback',))
  W[1]=0;V[1]=2;return ret(st)
 if k=='baseback':
  if w[1]==2:W[1]=0;return ret(N.YES)
  V[1]=0;return ret(st)
 raise Exception(st)
def materialize(h):
 scans=list(product(range(4),product(range(3),repeat=5)))
 S=[('start',)];ids={S[0]:0}
 rows=[]
 for st in S:
  for a,w in scans:
   d,x=symbol(st,a,w,h)
   if isinstance(d,tuple):
    if d not in ids:ids[d]=len(S);S.append(d)
    rows.append((ids[d],x))
   else:rows.append((d,x))
 q=len(S)
 rows=[N.Row(q+(d==N.NO) if isinstance(d,str) else d,x) for d,x in rows]
 return S,rows
cnt=0;mx=0
for h in range(1,5):
 S,rows=materialize(h);q=len(S)
 for n in range(7):
  F=tuple(i%2 for i in range(n))
  B=(n+2)**h
  ns=sorted(set(list(range(1,min(B+4,20)))+[max(1,B-1),B,B+1,B+2,B+3]))
  for s in ns:
   M=N.Machine(F,5,q,lambda z,a,w:rows[N.scan_index(z,a,w)])
   stage={0:2,**{j:1 for j in range(1,s+1)},s+1:2,s+2:1,s+4:2}
   M.tapes[4]=stage.copy();M.head[4]=s+1
   M.run(100*(h+1)*(s+n+2))
   assert M.s>=q,(h,n,s,S[M.s],M.t)
   x=max(s-2,0);m=n+2
   elapsed=2*x+s+6+2*n+m+6
   for _ in range(h):
    qx=x//m
    elapsed+=3*x+3*qx+5
    x=qx
   elapsed+=2*m+4 if s<=B+1 else 1
   assert M.t==elapsed,(h,n,s,M.t,elapsed)
   assert (M.s==q)==(s<=B+1),(h,n,s,M.s,q)
   assert {k:v for k,v in M.tapes[4].items() if v}==stage
   if M.s==q:
    assert M.head==[0,0,0,0,s+1] and M.h==0,(h,n,s,M.head,M.h)
    assert all(not v for tape in M.tapes[:4] for v in tape.values())
   cnt+=1;mx=max(mx,M.t)
 print('h',h,'states',q,'materialized rows',len(rows),flush=True)
print('D3524 actual native stage cut controls',cnt,'max physical elapsed',mx)
