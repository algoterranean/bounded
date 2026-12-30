"""Physical historical capped-clock transformation, never materialize variable power."""
from pathlib import Path
import importlib.util,sys,random
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('packed_q',p);P=importlib.util.module_from_spec(s);sys.modules[s.name]=P;s.loader.exec_module(P)

def fold(b,S,l,start=1):
    v=start;rows=[v]
    for _ in range(l):
        v=min(S,b*v);rows.append(v)
    return rows

def transform(n,k,p,t,d,T,old):
    assert 1<=p<=602*(n+2)**2 and k<=p and t>=1 and d>=1 and T>=1
    assert T<=128*(n+k+2+(p+2)**2+(t+2)**2)
    assert P.check_clock(k,t,d,old)
    b=n+2;B=k+2;m=max(b,p+2)
    assert B*B<=b**28 and m*m<=b**28
    assert T<=b**12*max(m,t)**2
    y=fold(b,T,28*d+40);v=fold(B,t,d)
    assert v[-1]==t
    for i in range(d+1):
        assert y[28*i]>=min(T,v[i]**2)
    assert y[28*d+28]>=min(T,max(m,t)**2)
    assert y[-1]==T
    return y

rng=random.Random(2026)
count=0; physical=0; blocks=0; rows=0
for n in (0,1,2,3,7,11,25):
 for d in (1,2,3,4,7,15,33,90):
  for _ in range(12):
   p=rng.randint(1,602*(n+2)**2);k=rng.randint(0,p);t=rng.randint(1,180)
   if fold(k+2,t,d)[-1]!=t:continue
   upper=128*(n+k+2+(p+2)**2+(t+2)**2)
   # Exercise near-bound endpoints without allocating old large rectangular wrapper.
   for T in (1,t,min(upper,1000),upper,rng.randint(1,upper)):
    old=P.pack_clock(k,t,d);y=transform(n,k,p,t,d,T,old)
    if T<=1000:
     out=P.pack_clock(n,T,len(y)-1)
     assert P.check_clock(n,T,len(y)-1,out)
     for i,x in enumerate(y):assert P.unhot(out[i*(T+1):(i+1)*(T+1)])==x
     physical+=1
    count+=1;blocks+=d+1;rows+=len(y)
print('paid clipped arithmetic cases',count,'actual historical old+new clock bytewords',physical,'verified block comparisons',blocks,'new paid rows',rows)
# Corrupted old packets cannot trigger accepted transform.
wrong=P.pack_clock(1,3,1);wrong[0]=1-wrong[0]
assert not P.check_clock(1,3,1,wrong)
print('forged old capped clock rejected')
