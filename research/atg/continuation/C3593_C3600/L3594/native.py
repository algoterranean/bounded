from pathlib import Path
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
sid=lambda k:K.ids[('fb',k)]
start=sid(('start',));ready=sid(('consume_start',));seal=sid(('verify',('seal',)));status=K.ids[('fb_status',)]
rng=random.Random(3594);rows=visits=terminal=spent=0
for case in range(140):
 F=N.encode_formula([[(rng.randrange(4),rng.randrange(2))for j in range(rng.randrange(4))]for i in range(rng.randrange(1,5))])
 n=len(F);assert n%3==0;m=n//3;s=rng.randrange(1,35)
 B=2*s+3*n+10*m+11
 M=N.Machine(F,5,q,K.row);M.s=start;M.h=0
 M.tapes[4]={0:2,**{j:1 for j in range(1,s+1)},s+1:2};M.head[4]=s+1
 first=last=None;j=tests=0
 while M.s not in (q,q+1,status):
  if M.s==ready:
   w=M.head[3];a=tuple(M.tapes[2].get(z+1,0)for z in range(w))
   x=(1<<w)+sum(v<<z for z,v in enumerate(a))
   assert x==j+1 and sum(M.tapes[4].get(z,0) for z in range(1,s+1))==s-j
   if first is None:first=M.t
   assert M.t<=first+j*B and (last is None or M.t-last<=B)
   last=M.t;j+=1;visits+=1
  if M.s==seal:tests+=1
  assert M.t<100000
  M.step()
 assert first is not None and M.t<=first+(s+1)*B
 if M.s==status and M.tapes[0].get(0,0)==0:
  assert tests==s;spent+=1
 else:terminal+=1
 rows+=M.t
print('L3594 independent actual paid-roster native controls',140,visits,'visits',terminal,'terminal/exhaust',spent,'spent',rows,'rows')
