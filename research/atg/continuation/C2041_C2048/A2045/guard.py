import sys,itertools,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2017_C2024/D2018'));import transport as T
N=T.N;S,q,rr=T.compile_source(('guard_start',),T.guard_step)
rng=random.Random(2045);cases=steps=coords=0
for _ in range(10):
 sk=[list(rng.randrange(4) for _ in range(rng.randrange(0,4))) for i in range(rng.randrange(0,4))]
 L=sum(map(len,sk))
 if L>7:continue
 def run(x):
  z=iter(x);C=tuple(tuple((v,next(z)) for v in c) for c in sk);F=N.encode_formula(C)
  K,h,ok=T.src_run(S,F);assert ok and T.rawparse(K)==T.spec(C)[0];return K,h
 base,h=run((0,)*L);one=[run(tuple(int(i==j) for i in range(L))) for j in range(L)]
 changes=[{t for t,(a,b) in enumerate(zip(h,hh)) if a[0]!=b[0]} for _,hh in one]
 assert all(not (a&b) for a,b in itertools.combinations(changes,2))
 outchange=[{i for i,(a,b) in enumerate(zip(base,K)) if a!=b} for K,_ in one]
 assert all(len(s)==1 for s in outchange) and len(set.union(set(),*outchange))==L
 for x in itertools.product((0,1),repeat=L):
  K,hh=run(x);assert len(h)==len(hh)
  assert all(a[1:4]==b[1:4] for a,b in zip(h,hh))
  for i,(a,b) in enumerate(zip(h,hh)):
   z=[j for j in range(L) if x[j] and i in changes[j]]
   assert b[0]==(one[z[0]][1][i][0] if z else a[0]);coords+=1
  expect=list(base)
  for j in range(L):
   if x[j]:
    for k in outchange[j]:expect[k]^=1
  assert tuple(expect)==K;cases+=1;steps+=len(hh)-1
print('guarded affine sign variants',cases,'steps',steps,'state coordinates',coords,'states',q)
