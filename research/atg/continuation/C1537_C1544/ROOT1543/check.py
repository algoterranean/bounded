from itertools import product
# finite controls: explicit bit table with prefix lengths and padded exact a bits.
def uint(n):
 b=bin(n)[2:]
 return '1'*len(b)+'0'+b
def take_uint(s,i):
 l=0
 while i<len(s) and s[i]=='1': l+=1;i+=1
 assert l and i<len(s) and s[i]=='0'
 i+=1
 assert i+l<=len(s)
 return int(s[i:i+l],2),i+l
def pack(a,pairs):
 out=uint(len(pairs))
 for ell,ad in pairs:out+=uint(ell)+uint(len(ad))+ad
 assert len(out)<=a
 return out+'0'*(a-len(out))
def decode(T):
 m,i=take_uint(T,0);P=[]
 for _ in range(m):
  ell,i=take_uint(T,i);l,i=take_uint(T,i)
  P.append((ell,T[i:i+l]));i+=l
 assert i<=len(T)
 return P
checks=0; pads=0
for a in (128,256,512,1024,2048,4096,8192):
 # toy advice o(ell), and super-slow number of bands
 pairs=[]
 for j in range(a.bit_length()):
  ell=(2**j)*a+(a//4)
  # O(log ell) bits; toy content arbitrary
  ad=(bin(ell^12345)[2:])
  try:T=pack(a,pairs+[(ell,ad)])
  except AssertionError:break
  pairs.append((ell,ad))
  assert len(T)==a and decode(T)==pairs
  checks+=1
 for j,(ell,ad) in enumerate(pairs):
  assert 2**j*a<=ell<=2**(j+1)*a
  # compact binary n=2^a and whole table overhead; check large enough bands.
  core='M|'+('1'+'0'*a)+'|'+T+'|'+('1'*(2*a))+'|'
  if len(core)<=ell:
   q=core+'0'*(ell-len(core))
   assert len(q)==ell and T in q and decode(T)[j]==(ell,ad)
   pads+=1
# first matching standard generator; table changes all outputs but exact match matters.
runs=0
for T in product([0,1],repeat=3):
 gs=[(T[0],),(T[1],T[2]),(T[0],T[2]),(T[2],)]
 for F in set(gs):
  t=gs.index(F)
  assert gs[t]==F and all(g!=F for g in gs[:t])
  runs+=1
print("table packing",checks,"self-including compact padding",pads,"first match",runs)

# exact padding-majority arithmetic (adversarial total length errors)
maj=0
for ell in range(8,65):
 bad=2**(ell-(ell//4))
 for header in range(1,ell//4-1):
  fibre=2**(ell-header)
  assert 2*bad<fibre
  maj+=1
print('combined padding majority controls',maj)
