from pathlib import Path
def msp(x,i):return x>>i
def smash1(q):return 1<<q.bit_length()
def bit(x,i):return (x>>i)&1
tails=appends=weighted=0
for q in range(64):
 n=q.bit_length()
 for i in range(n+1):
  assert (q>>i).bit_length()+i==n
  assert smash1(q)>>i==smash1(q>>i)
  if i<n:assert bit(smash1(q),i)==0
  tails+=1
 assert smash1(q)>>n==1
 for A in range(1<<n):
  Z=A+smash1(q)
  assert all(bit(Z,i)==bit(A,i) for i in range(n))
  assert Z>>n==1 and Z<=2*smash1(q) and Z>>(n+1)==0
  appends+=1
for q in range(1,12):
 for p in range(8):
  n,j=q.bit_length(),p.bit_length();K=n+j;w=smash1(q)*smash1(p)
  c=q if p==0 else smash1(q)*p
  assert c.bit_length()==K and smash1(c)==w
  for cur in [2*p,2*p+1]:
   if cur==0:continue
   W=smash1(q)*smash1(cur);assert W==2*w
   for A in range(1<<K):
    for e in (0,1):
     z=A+e*w
     assert all(bit(z,i)==bit(A,i) for i in range(K))
     assert bit(z,K)==e and z<=W and z>>(n+cur.bit_length())==0
     weighted+=1
print('primitive smash-tail cases',tails,'single append cases',appends,'actual two-carrier weighted step cases',weighted)
p=Path(__file__).resolve().parents[2]/'C2033_C2040/G2036/replay_export.py'
d={'__file__':str(p),'__name__':'z2163_formed'}
exec(p.read_text().split('codes=[parse')[0],d)
codes=[d['parse'](s) for s in Path('/tmp/Z2155-builder-codes.txt').read_text().splitlines()]
ev=d['ev']
def pack(xs,w):return sum(x<<(j*w) for j,x in enumerate(xs))
def car(n):return 0 if not n else 1<<(n-1)
# Old two bits, then exact AND of original bit0/1, then XOR of bit0/new.
plan=pack([2,0,1,3,0,2],2)
for A in range(4):
 b=(A&1)&((A>>1)&1);r=A+(b<<2);c=(r&1)^b;res=r+(c<<3)
 got=ev(codes[0],(car(2),car(2),A,car(2),plan))
 hist=ev(codes[1],(car(2),car(4),car(2),A,car(2),plan))
 assert got==res and hist==pack([A,r,res],4)
print('actual original Z2155 builder/history intrinsic calls',8,'exact fit and output')
