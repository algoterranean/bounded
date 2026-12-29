from pathlib import Path
from collections import Counter
from itertools import product
from functools import lru_cache
p=Path(__file__).resolve().parents[2]/'C2177_C2184/ROOT2183/check.py';D={'__file__':str(p.resolve())};exec(p.read_text().split('rng=random.Random(2183)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def schedule(w,r,m):
 b0=r&1;b1=(r>>1)&1;y=[b0,b1]
 for j in range(m):
  reveal=b0 and (b1 or j==0)
  y.append(((w>>j)&1)^(0 if reveal else (r>>(j+2))&1))
 d=m if b0 and b1 else (1 if b0 else 0)
 return tuple(y),d
@lru_cache(None)
def tasks(y,u,v):
 p=(y[0]&y[-1])^(y[1]|y[2]);q=(u[0]&u[1])^(y[-1]|y[0])
 taut=(((0,0),(0,1)),((1,0),(1,1)))
 if p and y[2]:C1=taut+(((0,0),),((0,1),))
 else:C1=taut+(((p,y[-1]),),)
 if q and u[0]:C2=taut+(((1,0),),((1,1),))
 else:C2=taut+(((q,u[1]),),)
 G1,G2=enc(C1),enc(C2);J1,J2=left(G1),left(G2)
 a1=Q.val(J1,mark((0,)+u));a2=Q.val(J2,mark((0,)+v))
 assert a1==Q.val(G1,mark(u)) and a2==Q.val(G2,mark(v))
 present1=bool(sol(G1));present2=bool(sol(G2))
 assert not present1 or len(sol(G1))>=2
 assert not present2 or len(sol(G2))>=2
 return (y,u,v),(not present1 or a1) and (not present2 or a2),(present1,present2)
r=random.Random(2205);cases=0;counts=[0,0,0,0,0];minmass=1.0
for _ in range(25):
 m=3;C=tuple((((i,0),(i,1))) for i in range(m))+tuple(tuple((r.randrange(m),r.randrange(2)) for _ in range(r.randrange(1,4))) for _ in range(r.randrange(1,5)))
 A0=enc(C);W=sol(A0)
 if not W:continue
 def measure(wlist):
  M=Counter();good=Counter()
  for w in wlist:
   for R in range(1<<(m+2)):
    y,d=schedule(w,R,m)
    for u in product((0,1),repeat=2):
     for v in product((0,1),repeat=2):
      z,ok,pp=tasks(y,u,v);M[z]+=1
      counts[0]+=1;counts[1]+=pp[0];counts[2]+=pp[1]
      if ok and d<=1:good[z]+=1
  return M,good
 dummy,dg=measure(range(1<<m));den=1<<(2*m+6)
 for w in W:
  val=sum(b<<j for j,b in enumerate(w));real,rg=measure((val,));total=1<<(m+6);a=sum(rg.values());assert a*16>=3*total
  minmass=min(minmass,a/total)
  for z,k in rg.items():
   d=m if z[0][0] and z[0][1] else (1 if z[0][0] else 0)
   assert dummy[z]*(1<<d)==k*(1<<m);assert dg[z]==dummy[z];counts[3]+=1
  assert sum(dg.values())*2*total>=a*den;counts[4]+=1
 cases+=1
print('actual adaptive nonlinear J controls',cases,counts,'min real joint low-leak mass',minmass,'unique raw task paths checked',tasks.cache_info().misses)
