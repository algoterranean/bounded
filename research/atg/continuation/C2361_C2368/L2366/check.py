from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
# Easy mock generator: not cryptographic; literal seed+matching output control.
count=0;thresholds=0
for n in range(1,8):
 image={ (s<<n)|((3*s+1)% (1<<n)):s for s in range(1<<n)}
 assert len(image)<=1<<n
 for mod in range(2,6):
  hits=[a for a in image if a%mod==0]
  assert len(hits)<=1<<n;thresholds+=1
  for a in hits[:8]:
   seed=image[a]; bits=tuple((seed>>j)&1 for j in range(n))
   F=raw.encode([((j,b),) for j,b in enumerate(bits)])
   assert raw.verify(F,raw.mark(bits))
   bad=(1-bits[0],)+bits[1:]
   assert not raw.verify(F,raw.mark(bad));count+=2
rows=0
for r in range(1,10):
 for B in range(8):
  for t in range(1,11):
   S=[x for x in range(r,500) if x%(r+1)==0]
   fst=S[0]; tail=[x for x in S if x>max(t,fst)][:B+1]
   A={fst,*tail}
   assert len(A)==B+2 and len(A)>B and A<=set(S)
   rows+=1
inv=0
for n in range(2,10):
 for r in range(1,n+1):
  m=min(n,r*((n+1).bit_length()))
  M=1<<m
  # Toy permutation; inversion brute force finite, no security claim.
  for k in range(min(M,16)):
   p=next(p for p in range(M) if (3*p+1)%M==k)
   assert (3*p+1)%M==k;inv+=1
print(f'finite rare support tests={thresholds} actual raw projected Val checks={count} diagonal finite rows={rows} fixed-width mock permutation inversions={inv}; easy controls only')
