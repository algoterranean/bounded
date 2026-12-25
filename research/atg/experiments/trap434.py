"""Finite check of ordinary native CNF trap branch; toy checker, not PA."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf,V,parse
# inputs f,w,b,p marked, gate 5=f&w,6=(~b)&5,7=b&p,8=6|7.
# marker 9, greatest var fixed by gate clauses + marker.
def andg(a,b,z):return [[-a,-b,z],[a,-z],[b,-z]]
def org(a,b,z):return [[a,b,-z],[-a,z],[-b,z]]
cases=0
for f in (0,1):
 for pad in (0,1,3):
  C=[[9],[1 if f else -1]]+andg(1,2,5)+andg(-3,5,6)+andg(3,4,7)+org(6,7,8)+[[8]]+[[1,-1]]*pad
  # andg supports signed literals by literal negation.
  F=cnf(C);cl,m=parse(F);assert m==9
  valid=0
  for f0,w,b,p in product((0,1),repeat=4):
   y5=f0&w;y6=(1-b)&y5;y7=b&p;y8=y6|y7
   a=''.join(map(str,[f0,w,b,p,y5,y6,y7,y8,1]))
   ok=V(F,a)
   assert ok==(f0==f and bool((not b and f0 and w) or (b and p)))
   valid+=ok;cases+=1
   if ok and not b: assert f0==w==1
  assert valid>0
print("PI197 actual native trap branch gate controls",cases)
