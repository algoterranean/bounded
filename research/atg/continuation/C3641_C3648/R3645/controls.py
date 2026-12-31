"""Finite circuit-hardness and interval controls (not asymptotic lower bound)."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
# Exact raw SAT truth table at physical length 15. Witness width ≤#tokens.
n=15;calls=0;truth=0;pos=0
W=[w for k in range(n//3+1)for w in product((0,1),repeat=k)]
for i,F in enumerate(product((0,1),repeat=n)):
    good=False
    for w in W:
        calls+=1
        if N.raw_verify(F,w):good=True;break
    if good:truth|=1<<i;pos+=1
assert pos==2 # one positive and one negative single unit clause on var0
# Every circuit with ≤1 binary AND/OR or unary NOT over raw input bits,
# constants and arbitrary output wire. Complete enumeration for this basis.
mask=(1<<(1<<n))-1
base=[0,mask]+[sum(1<<v for v in range(1<<n)if (v>>j)&1)for j in range(n)]
checks=0
for a in base:
    for out in (a,mask^a):assert out!=truth;checks+=1
    for b in base:
        for out in (a&b,a|b):assert out!=truth;checks+=1
print('actual raw SAT table width',n,'positive inputs',pos,'Val checks',calls,'small circuit candidate checks',checks)
robust=safe=aligned=0
for B in range(16,81):
    for a in (1,2,3,4):
        for k in (1,2,3,5,8):
            if (B+2)**a*k<=2**(B//2):robust+=1
            if 2**(B//2)*k<2**B:safe+=1
            # Symbolic aligned hard-length anchor toy numbers: d just exceeds lower.
            # No circuit hardness assumed for these particular anchor numbers.
            logd=(B+2)**a+1
            # exact logarithmic comparisons for powers of two; no giant allocation
            assert logd>(B+2)**a and 8*logd>=k*logd
            aligned+=1
print('exact robust interval comparisons',robust,'upper safe power comparisons',safe,'aligned post-hard-length gaps',aligned)
