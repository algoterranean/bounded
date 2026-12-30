from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2201_C2208/Z2203'))
from affine import *
from collections import defaultdict
from itertools import product
anchors=[enc((((0,1),),((1,0),(1,1)))),enc((((0,0),(0,1)),((1,0),)))]
def left(G):
 H=enc((((0,0),(0,1)),)+tuple(((0,1),)+tuple((v+1,b) for v,b in cl) for cl in parsed(G)))
 return enc(parsed(H)+(((0,0),),))
def refine(seed):
 i,branch,s0,s1,nonce,bad=seed;A=anchors[i];s=(s0,s1)
 if branch==0:
  L=(1|(s0<<2),2|(s1<<3));n=4
  J=build(A,L,s,n)[2];c=certificate(n,L,s)
  if bad:c=c[:-1]
  rec=('receipt',c);active=verify(A,J,c)
 else:
  G=enc((((0,s0),),((1,s1),)));J=left(G);w=mark((0,s0,s1^bad));rec=('witness',w);active=Q.val(J,w)
 return (i,A,J) if active else ('sentinel',i),rec
def checked(public,rec):
 if public[0]=='sentinel':return False
 i,A,J=public
 assert A==anchors[i]
 tag,c=rec
 return (verify(A,J,c) if tag=='receipt' else Q.val(J,c))
fib=defaultdict(list);seeds=list(product((0,1),repeat=6))
for seed in seeds:
 out,rec=refine(seed);fib[out].append(seed)
 assert checked(out,rec)==(out[0]!='sentinel')
recovered=0;collisions=0
for public,ss in fib.items():
 if public[0]=='sentinel':continue
 collisions+=len(ss)>1
 for u in ss:
  out,rec=refine(u);assert out==public and checked(public,rec);recovered+=1
print('actual refinement tagged fibers',len(seeds),'active preimages',recovered,'colliding legal fibers',collisions,'active outputs',sum(k[0]!='sentinel' for k in fib))
fail=[{1},{2,3},set()];err=sum(map(len,fail))
assert all(len(f)*3<=err*3 for f in fail)
for successes in (({0,2},{1,3}),({0,1},{2,3})):
 assert not (successes[0]&successes[1])
print('tagged failure bounds',err,24,[len(f) for f in fail],8,'independent good-length intersections may be empty')
