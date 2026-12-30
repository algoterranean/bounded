from pathlib import Path
import random
p=Path(__file__).resolve().parents[2]/'C2033_C2040/G2036/replay_export.py'
d={'__file__':str(p),'__name__':'z2179_formed'}
exec(p.read_text().split('codes=[parse')[0],d)
codes=[d['parse'](s) for s in Path('/tmp/Z2155-builder-codes.txt').read_text().splitlines()]
ev=d['ev']
def pack(xs,w):return sum(x<<(j*w) for j,x in enumerate(xs))
def car(n):return 0 if not n else 1<<(n-1)
def bit(x,i):return (x>>i)&1
random.seed(2179)
power=0
for q in range(128):
 for b in range(128):
  if q.bit_length()!=b.bit_length():continue
  assert 1<<q.bit_length()==1<<b.bit_length()
  assert (1<<q.bit_length())>>1==car(q.bit_length())
  power+=1
states=same=born=bits=raw=0
for n in range(5):
 for k in range(1,7):
  pw=max(1,(n+k).bit_length()); gs=[]
  for j in range(k):
   tag=random.randrange(4) if n+j else random.randrange(2)
   gs.append((tag,random.randrange(n+j) if n+j else 0,random.randrange(n+j) if n+j else 0))
  plan=pack(sum((list(g) for g in gs),[]),pw)
  for A in range(1<<n):
   E={q:ev(codes[0],(q,car(n),A,car(pw),plan)) for q in range(1<<k)}
   for q,v in E.items():
    assert v==E[car(q.bit_length())]
    same+=1
    for b,w in E.items():
     if b.bit_length()>q.bit_length():continue
     assert v%2**(n+b.bit_length())==w%2**(n+b.bit_length())
     bits+=n+b.bit_length();states+=1
     if b:
      j=(b>>1).bit_length(); tag,x,y=gs[j]; z=n+j
      if x<z and y<z:
       out=[0,1,bit(v,x)*bit(v,y),bit(v,x)^bit(v,y)][tag]
       assert bit(v,z)==out
       born+=1
    assert v%(2**n)==A
    raw+=n
print('equal-power checks',power,'actual equal-length states',same,'actual birth carrier pairs',states,'persisted bits',bits,'actual final gate identities',born,'old input bit checks',raw)
