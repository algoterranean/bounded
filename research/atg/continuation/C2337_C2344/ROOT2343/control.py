from pathlib import Path
from itertools import product
from fractions import Fraction as F
import math,random,sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import enc,Q
rng=random.Random(2343)

def ceilroot(x,k):
    lo,hi=0,1
    while hi**k<x:hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**k>=x:hi=mid
        else:lo=mid
    return hi

ncontrols=0
for a,q,C,alpha in product((1,2,5),(1,2,4),(1,6,17),(F(1,4),F(1,8))):
    j=2
    while 2*a>=q*j:j+=2
    k=1
    while alpha*k<=j*(C+2):k+=1
    assert 2*a<q*j and alpha*k>j*(C+2)
    for m in (2,7,23,129,997):
        n=m**(j//2)
        assert ceilroot(n,j)<=m and m**j==n*n
        assert m**(2*a)<n**(2*q) # upper time calibration
        assert m**(k*alpha.numerator)>n**(C*alpha.denominator)
        ncontrols+=1
print('exact HSG length/exponent schedules',ncontrols,flush=True)

# Every arbitrarily sparse sequence of good padding lengths has an
# unbounded inverse input sequence with the required exact pad interval.
padded=0
for C in (2,3,5,8):
  for bits in range(12,121,3):
    N=2**bits+123
    n=ceilroot(N,C+1)
    if n**C<=N:
        assert N<=n**(C+1)
        padded+=1
print('exact sparse good-length inverse checks',padded,flush=True)

def probability(good,p,b):
    hits=sum(w[:len(p)]==p for w in good)
    return F(hits,2**(b-len(p)))
def est(good,p,b,eps,adversarial=True):
    v=probability(good,p,b)
    # Each reply forced outside promise gap, arbitrary within.
    best=F(0)
    for j in range(int(1/eps)+1):
        t=j*eps
        if v>=t+eps:ans=True
        elif v<=t-eps:ans=False
        else:ans=bool(rng.randrange(2)) if adversarial else True
        if ans:best=t
    assert abs(best-v)<=2*eps
    return best
def greedy(good,b):
    p=();eps=F(1,64*(b+1));assert probability(good,p,b)>=F(1,2)
    for _ in range(b):
        old=probability(good,p,b)
        p0,p1=p+(0,),p+(1,)
        p=p1 if est(good,p1,b,eps)>=est(good,p0,b,eps) else p0
        assert probability(good,p,b)>=old-4*eps
    assert p in good
    return p

trials=valid=0
for b in range(2,8):
    words=list(product((0,1),repeat=b))
    for _ in range(16):
        good=set(rng.sample(words,rng.randrange(len(words)//2,len(words)+1)))
        p=greedy(good,b);assert p in good;trials+=1
    # Actual marked raw verifier used as the candidate success predicate:
    # one unit restricting a public bit, exact declared width via tautological marker.
    for index in range(b):
        for bit in (0,1):
            raw=enc((((index,bit),),((b-1,0),(b-1,1))))
            good={w for w in words if Q.val(raw,Q.mark(w))}
            valid+=len(words)
            assert len(good)==len(words)//2
            p=greedy(good,b);assert Q.val(raw,Q.mark(p));trials+=1;valid+=1
print('adversarial gap-grid verified search trials',trials,'actual raw Val checks',valid,flush=True)
# NP-machine hypothesis length/rate padding needs strict exponent gap.
np_pad=0
for eps,q in product((F(1,8),F(1,3),F(2,3)),(1,2,5)):
    k=1
    while k*eps<=q:k+=1
    for n in (2,5,16,99):
        m=n**k
        assert ceilroot(m,k)==n
        assert m**eps.numerator>n**(q*eps.denominator)
        np_pad+=1
print('exact NP-machine hypothesis padding/rate controls',np_pad,flush=True)
