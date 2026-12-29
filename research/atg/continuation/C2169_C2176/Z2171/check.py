from pathlib import Path
import random
p=Path(__file__).resolve().parents[2]/'C2033_C2040/G2036/replay_export.py'
d={'__file__':str(p),'__name__':'z2171_formed'}
exec(p.read_text().split('codes=[parse')[0],d)
codes=[d['parse'](s) for s in Path('/tmp/Z2155-builder-codes.txt').read_text().splitlines()]
ev=d['ev']
def pack(xs,w):return sum(x<<(j*w) for j,x in enumerate(xs))
def car(n):return 0 if not n else 1<<(n-1)
def bit(x,i):return (x>>i)&1
random.seed(2171)
fit=steps=old=sibling=hist=0
for n in range(5):
 for k in range(1,7):
  # all four tags and legal earlier gate sources; constant ones allow n=0
  plan=[]
  for j in range(k):
   tag=random.randrange(4) if n+j else random.randrange(2)
   x=random.randrange(n+j) if n+j else 0
   y=random.randrange(n+j) if n+j else 0
   plan.append((tag,x,y))
  pw=max(1,(n+k).bit_length())
  raw=pack(sum((list(g) for g in plan),[]),pw)
  for A in range(1<<n):
   states=[A]
   for j,(tag,x,y) in enumerate(plan):
    r=states[-1]
    val=[0,1,bit(r,x)*bit(r,y),bit(r,x)^bit(r,y)][tag]
    states.append(r+(val<<(n+j)))
   for q in range(1<<k):
    j=q.bit_length()
    actual=ev(codes[0],(q,car(n),A,car(pw),raw))
    assert actual==states[j] and actual>>(n+j)==0
    fit+=1
    if q:
     p=q>>1
     r=ev(codes[0],(p,car(n),A,car(pw),raw))
     assert actual==r+(bit(states[j],n+j-1)<<(n+j-1))
     for i in range(n+j-1):
      assert bit(actual,i)==bit(r,i)
      old+=1
     steps+=1
     if p:
      assert actual==ev(codes[0],(q^1,car(n),A,car(pw),raw))
      sibling+=1
   # genuine packed history control, not a proof of uniform history bound.
   hw=n+k
   H=ev(codes[1],(car(k),car(hw),car(n),A,car(pw),raw))
   assert H==pack(states,hw)
   hist+=1
print('actual guarded generator direct fit',fit,'actual steps',steps,'preserved bits',old,'sibling checks',sibling,'packed history controls',hist)
