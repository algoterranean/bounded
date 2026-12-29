"""Actual L2302 native Q + finite two-path collision repair calibration."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Fr
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q
m=3
FA=enc([[(0,1)],[(m-1,0),(m-1,1)]])
FB=enc([[(0,0)],[(m-1,0),(m-1,1)]])
def w(b,t):return (b,t,0)
def branch(A,sig):
    called=[(FA,(0,)*m),(FA,w(1,sig[0])),(FB,(1,)*m),(FB,w(0,sig[3]))]
    signs=[];first=None
    for F,x in called:
        hit=next((a for a in A if Q.val(F,Q.mark(a))),None)
        signs.append(int(hit is not None))
        if first is None and hit is None and Q.val(F,Q.mark(x)):first=x
    v=sum(z<<(3-i) for i,z in enumerate(signs))
    return first,v
# All 2^6 opaque paths; independent tiny representative list varies irrelevant bits.
Omega=list(product((0,1),repeat=6));A=[];tot=0;count=0;tensor=0;potchecks=0
tau=Fr(1,4)
for turn in range(5):
    Y=[branch(A,s)[0] for s in Omega];v=[branch(A,s)[1] for s in Omega]
    p=Counter(y for y in Y if y is not None);kappa=sum((Fr(c,len(Omega))**2 for c in p.values()),Fr(0))
    # Explicit finite frequency calibration, not theoretical PRG implementation.
    sample=[(a,turn%2,0,b,0,turn%2) for a,b in product((0,1),repeat=2)]
    freq=Counter(branch(A,s)[0] for s in sample if branch(A,s)[0] is not None)
    assert all(Fr(freq[y],len(sample))==Fr(c,len(Omega)) for y,c in p.items())
    if not freq:
        assert not p;print('final exact full-cube safe',len(Omega),'potential',Fr(sum(v),len(v)));break
    best=max(freq,key=lambda k:(freq[k],k));assert Fr(freq[best],len(sample))>=tau/2
    # two-path support filter on exactly one label bit; equality over F2.
    relevant=0 if len(A)==0 else 3
    for s,t in product(Omega,repeat=2):
        a,b=branch(A,s)[0],branch(A,t)[0]
        assert bool(a is not None and a==b)==bool(1 ^ s[relevant] ^ t[relevant]);tensor+=1
    A.append(best);V=[branch(A,s)[1] for s in Omega]
    assert all(a<=b for a,b in zip(v,V))
    assert all(a<b for a,b,y in zip(v,V,Y) if y==best)
    gain=Fr(sum(V)-sum(v),len(v));assert gain>=tau/4
    potchecks+=len(v);count+=1
    print('promotion',turn,'actual word',best,'collision',kappa,'gain',gain,'sample paths',len(sample),flush=True)
assert len(A)==2
# Real native initial NO repeat failure then repaired native actual paths.
qbits=packets=0
E,ep,u=compile_portfolio(())
for F,x0 in ((FA,(0,)*m),(FB,(1,)*m)):
    z,hit,T=run_portfolio(E,ep,u,(),F)
    assert hit is None and Q.qcheck(E,u,F,Q.mark(x0),z,ep)
    x=w(int(F==FA),T%2)
    assert Q.val(F,Q.mark(x)) and not Q.qcheck(E,u,F,Q.mark(x),z,ep)
    qbits+=len(z);packets+=1
E,ep,u=compile_portfolio(A)
for F,x0 in ((FA,(0,)*m),(FB,(1,)*m)):
    z,hit,T=run_portfolio(E,ep,u,A,F);assert hit is not None
    assert Q.qcheck(E,u,F,Q.mark(x0),z,ep) and Q.qcheck(E,u,F,Q.mark(w(int(F==FA),T%2)),z,ep)
    qbits+=len(z);packets+=1
print('native full Q',packets,'bits',qbits,'promotions',count,'lex gain checks',potchecks,'two-path equality checks',tensor)
# Unit-key real Val counterexample: every path offended and collision vanishes.
pairs=0
for n in range(1,6):
    W=list(product((0,1),repeat=n))
    for x in W:
        F=enc([[(i,b)] for i,b in enumerate(x)])
        for y in W:assert Q.val(F,Q.mark(y))==(x==y);pairs+=1
    collision=sum(Fr(1,2**n)**2 for _ in W);assert collision==Fr(1,2**n)
print('actual distinct unit-label collisions, raw comparisons',pairs)
# Error/mode/atom threshold independently over exact finite rational distributions.
rng=random.Random(2340);tests=0
for _ in range(300):
    P=[Fr(rng.randrange(8),64) for _ in range(8)]
    if sum(P)>1:continue
    Qs=[max(Fr(0),x+Fr(rng.randrange(-2,3),64)) for x in P]
    t=Fr(8,64);err=t/4
    assert all(abs(a-b)<=err for a,b in zip(P,Qs))
    kappa=sum(x*x for x in P)
    if kappa>=t:assert max(Qs)>=3*t/4
    j=max(range(8),key=lambda j:Qs[j])
    if Qs[j]>=t/2:assert P[j]>=t/4
    tests+=1
print('exact adaptive frequency error/threshold tests',tests)
