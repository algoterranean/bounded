from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Qq
p=Path(__file__).resolve().parents[2]/'C2233_C2240/A2237/check.py'
D={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2237)')[0],D)
make,pack,unpack,Q=[D[x] for x in ('make','pack','unpack','Q')]
def orient(k,mask):
 return [2*i+bit^((mask>>i)&1) for i in range(k) for bit in (0,1)]
def witness(b,S,z,labels):
 return pack(b,S,len(z),z,[(z.index(a),s^a) for s,a in zip(S,labels)])
def transform(b,S,c,w,z):
 old,ans=unpack(b,S,c,w)
 assert sorted(old)==sorted(z) and len(set(z))==len(z)
 return pack(b,S,c,z,[(z.index(old[i]),p) for i,p in ans])
checks=0; transports=0
for k in (1,2,3):
 b=3;c=2*k;S0=[1,2];S1=[3]
 A=make(b,S0,c);F=make(b,S1,c)
 root={};child={}
 for q,mask in product(range(2),range(1<<k)):
  z=orient(k,mask);w=witness(b,S0,z,[q,(q+1)%c]);assert Q.val(A,w)
  root[q,mask]=w;checks+=1
  for private in (0,1):
   y=witness(b,S1,z,[0 if not private else c-1]);assert Q.val(F,y)
   child[q,mask,private]=w,y;checks+=1
 # Actual parent and child share exactly distribution on marked separator.
 assert Counter(root.values())==Counter({w:a//2 for w,a in Counter(x[0] for x in child.values()).items()})
 assert len(set(root.values()))==2**(k+1)
 for q,mt in root:
  tgt=orient(k,mt);out=Counter()
  for ms,private in product(range(1<<k),range(2)):
   w,y=child[q,ms,private]
   wt=transform(b,S0,c,w,tgt);yt=transform(b,S1,c,y,tgt)
   assert wt==root[q,mt] and Q.val(A,wt) and Q.val(F,yt)
   assert yt==child[q,mt,private][1];out[yt]+=1
   transports+=1;checks+=2
  assert out==Counter({child[q,mt,a][1]:1<<k for a in (0,1)})
 # direct and quotient hit masses
 assert sum(1 for s in root if s[0]==0)==1<<k
 print('actual paired-pad family',k,'separator support',len(root),'quotient',2,'exact transport cases',2**(2*k+2),'raw bits',len(A)+len(F))
# Legal but biased repair can change downstream marginal by 1/2.
uniform={0:Qq(1,2),1:Qq(1,2)};biased={0:Qq(1),1:Qq(0)}
assert sum(abs(uniform[x]-biased[x]) for x in uniform)/2==Qq(1,2)
# Non-equivariant literal first-position pin violates the swap.
assert orient(1,0)[0]==0 and orient(1,1)[0]==1
print('actual historical Val checks',checks,'exact witness tuple transports',transports,'bias TV',Qq(1,2))
