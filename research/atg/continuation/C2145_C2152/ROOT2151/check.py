from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/D2002'))
from pipeline import *
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q

def capped(b,B,j):
 x=1
 for _ in range(j):x=min(B,b*x)
 return x
count=0
for a in range(2,7):
 for b in range(2,a+1):
  for j in range(1,5):
   for d in range(1,5):
    for L in range(1,4):
     for C in range(1,4):
      p=min(31,a**j);t=min(31,b**d)
      S=min(200,C*(p+t+a-2+L)**C);B=max(1,p,t,S)
      # Original actual one-hot packed clock representations.
      assert Q.check_clock(a-2,p,j,Q.pack_clock(a-2,p,j))
      assert Q.check_clock(b-2,t,d,Q.pack_clock(b-2,t,d))
      assert S<=min(B,C*capped(p+t+(a-2)+L,B,C))
      dp=C*(j+d+L+3)
      assert capped(a,S,dp)==S
      W=Q.pack_clock(a-2,S,dp)
      assert Q.check_clock(a-2,S,dp,W) and len(W)==(dp+1)*(S+1)+1
      count+=1
print('actual historical packed clock two-stage transfer controls',count,flush=True)
# Existing real native two-stage physical backend: actual source and target histories,
# actual generated literal wrapper and original Q, not a host-only simulated time.
P,_,_=compile_source(('busy',),busy_step)
E,q,rows=target();comp=Pipeline(P,E);wire=comp.compile();assert N.parse(wire,5) is not None
F=();K,ph=source_run(P,F);M=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);hist=[snap_target(M)]
while M.s<q:M.step();hist.append(snap_target(M))
rec=[];stats=replay(comp,F,K,ph,hist,q,sink=rec.append)
p,t,S=len(ph)-1,len(hist)-1,len(rec)-1
assert S==stats[2] and p>0 and t>0
a,b=len(F)+2,len(K)+2
j=d=1;L=1;C=3
# Adjust only explicit fixed constants for this concrete measured fixture.
while not S<=min(max(1,p,t,S),C*capped(p+t+a-2+L,max(1,p,t,S),C)):C+=1
dp=C*(j+d+L+3)
assert b<=a and Q.check_clock(a-2,p,j,Q.pack_clock(a-2,p,j))
old=Q.build(E,K,[(i,*z) for i,z in enumerate(hist)],d,())
new=Q.build(wire,F,rec,dp,())
assert Q.check_q(E,Q.mark(K),Q.mark((1,)*d),Q.mark(()),old)
assert Q.check_q(wire,Q.mark(F),Q.mark((1,)*dp),Q.mark(()),new)
assert len(new.clock)==(dp+1)*(S+1)+1
print('actual physical two-stage Q',p,t,S,'C',C,'new unary degree',dp,'old/new clock bits',len(old.clock),len(new.clock),'full wrapper trace bits',len(new.trace),flush=True)
