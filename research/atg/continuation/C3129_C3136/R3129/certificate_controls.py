from frontier import DAG,normalize,verify_certificate,check
from itertools import product
from random import Random
R=Random(3129);n=0;bad=0;fib=0
for h in range(1,7):
 for trial in range(40):
  G=DAG(h+2)
  for _ in range(20):
   a,b=(R.randrange(len(G.g)) for _ in range(2))
   if R.randrange(6)==0:G.const(R.randrange(2))
   elif R.randrange(2):G.add(a,b)
   else:G.mul(a,b)
  roots=[R.randrange(len(G.g)) for _ in range(5)]
  frozen={h:R.randrange(2),h+1:R.randrange(2)};active=list(range(h))
  C=normalize(G,roots,active,frozen,cert=True)
  assert verify_certificate(G,roots,active,frozen,C);n+=1
  O,aux,rho,live,forms=C
  assert not verify_certificate(G,roots,active,frozen,(O,aux,rho+1,live,forms));bad+=1
  f=dict(forms);i=next(iter(f));f[i]^=1
  assert not verify_certificate(G,roots,active,frozen,(O,aux,rho,live,f));bad+=1
  f=dict(forms);del f[i]
  assert not verify_certificate(G,roots,active,frozen,(O,aux,rho,live,f));bad+=1
  s,r,_,fiber=check(G,roots,active,frozen)
  if s+r<h:assert len(fiber)%2==0 and len(fiber)>1;fib+=1
print('symbolic local source certificates',n,'tamper rejects',bad,'nonzero even certified fibers',fib)
