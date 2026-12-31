from pathlib import Path
from itertools import product
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full();N=full.N;q=K.q
sid=lambda k:K.ids[('fb',k)]
start=sid(('start',));ready=sid(('consume_start',));seal=sid(('verify',('seal',)));status=K.ids[('fb_status',)]
rng=random.Random(3602);rows=prefixes=paid=yes=no=spent=initial=0
for i in range(180):
 clauses=[[(rng.randrange(4),rng.randrange(2))for j in range(rng.randrange(4))]for k in range(rng.randrange(1,5))]
 if i<4:clauses=[[]]
 F=N.encode_formula(clauses);n=len(F);s=(1<<(n+1))-1 if i<4 else rng.randrange(1,45)
 if i>=4:
  M=N.Machine(F,5,q,K.row)
  while M.s!=ready:
   assert M.t<=2*n+6
   M.step()
  assert M.t==2*n+6 and M.h==n+1 and M.head[2:]==[1,0,2] and M.head[0]==0
  assert M.tapes[2][0]==2 and M.tapes[2][1]==2
  assert [M.tapes[4].get(k,0)for k in range(3)]==[2,1,2] and M.tapes[0].get(0,0)==0
  initial+=1
 M=N.Machine(F,5,q,K.row);M.s=start;M.h=0
 M.tapes[4]={0:2,**{j:1 for j in range(1,s+1)},s+1:2};M.head[4]=s+1
 vals=[]
 while M.s not in (q,q+1,status):
  if M.s==ready:
   assert not any(vals);prefixes+=1
  if M.s==seal:
   width=M.head[3];a=tuple(M.tapes[2].get(k+1,0)for k in range(width))
   assert (1<<width)+sum(v<<k for k,v in enumerate(a))==len(vals)+1
   vals.append(N.raw_verify(F,a))
  assert M.t<100000
  M.step()
 if M.s==q:
  assert vals[-1] and not any(vals[:-1]);yes+=1
 elif M.s==q+1 or M.tapes[0].get(0,0)==1:
  assert not any(vals) and len(vals)==((1<<(n+1))-1)
  assert not any(N.raw_verify(F,x)for w in range(n+1)for x in product((0,1),repeat=w))
  no+=1
 else:
  assert len(vals)==s and not any(vals);spent+=1
 rows+=M.t;paid+=len(vals)
print('signed stages',180,'initial ready',initial,'rejected prefixes',prefixes,'paid',paid,'YES',yes,'NO',no,'spent',spent,'rows',rows)
