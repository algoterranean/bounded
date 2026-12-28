"""Finite section/retraction algebra controls, not actual native W simulation."""
import random, itertools
from collections import Counter
from fractions import Fraction
r=random.Random(1443)
perms=0; weights=0; checks=0; powers=0

def vp(x,p):
 c=0
 while x%p==0: x//=p;c+=1
 return c
for n in range(1,5):
 for m in range(n,5):
  A=range(1<<n); H=range(1<<m); labels=list(itertools.product(A,H))
  for _ in range(12):
   valid={a for a in A if r.getrandbits(1)}; img=dict(zip(sorted(valid),r.sample(list(H),len(valid))))
   sec={a:(img[a] if a in valid else r.choice(H)) for a in A}
   inv={h:a for a,h in img.items()}; ret={h:inv[h] if h in inv else r.choice(A) for h in H}
   S=lambda ah:(ah[0],ah[1]^sec[ah[0]])
   R=lambda ah:(ah[0]^ret[ah[1]],ah[1])
   assert len({S(x) for x in labels})==len(labels)==len({R(x) for x in labels})
   assert all(S(S(x))==x and R(R(x))==x for x in labels); perms+=len(labels)
   L=2**(n+m+1)
   g={x:2**r.randrange(1,5)*3**r.randrange(4)*5**r.randrange(3) for x in labels}
   K={x:g[x] if x[0] in valid and x[1]==sec[x[0]] else L for x in labels}
   V={(a,h):g[a,sec[a]] if a in valid and h==0 else L for a,h in labels}
   C={(a,h):g[ret[h],h] if h in inv and a==0 else L for a,h in labels}
   for a,h in labels:
    assert ((a in valid and h==sec[a])==(h in inv and a==ret[h]))
    assert V[S((a,h))]==K[a,h]==C[R((a,h))]
    assert V[S(R((a,h)))]==C[a,h]
    weights+=1
   for p in (2,3,5,7):
    vk=[0]+[vp(K[x],p) for x in labels]; vv=[0]+[vp(V[x],p) for x in labels]; vc=[0]+[vp(C[x],p) for x in labels]
    for h in range(1,max(vk)+2):
     assert sum(x<h for x in vk)==sum(x<h for x in vv)==sum(x<h for x in vc);checks+=1
    # Algebraic convolution exact copy spectra, no huge explicit matrices.
    def conv(a,b):
     c=Counter()
     for x,i in a.items():
      for y,j in b.items():c[x+y]+=i*j
     return c
    for k in (1,2,3):
     ak=av=ac=Counter({0:1})
     for _ in range(k):ak=conv(ak,Counter(vk));av=conv(av,Counter(vv));ac=conv(ac,Counter(vc))
     assert ak==av==ac
     q=Fraction(1,2); assert sum(i*q**v for v,i in ak.items())==sum(i*q**v for v,i in av.items()); powers+=1
print(f'involution label controls={perms}; weighted graph transport controls={weights}; prime-precision controls={checks}; exact power-spectrum controls={powers}')
