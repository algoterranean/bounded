from density import *
from itertools import product
from fractions import Fraction
import random
rng=random.Random(2363)
# Uniform one-bit seed table, tau=1, eta=1/4, ceil(3tau*M/4)=2.
A=((0,),(1,));need=2
E,ep,u=compile_density(A,need)
Fs=[enc([[(0,0),(0,1)]]),enc([[(0,1)]]),enc([[(0,0)]])]
qbits=0
for F in Fs:
    z,hits,T=run_density(E,ep,u,A,need,F)
    cert=certificate(F,A,hits,need)
    assert cert==(len(hits)>=need)
    if not cert:
        valid=Q.mark(A[hits[0]])
        assert Q.val(F,valid) and not Q.qcheck(E,u,F,valid,z,ep)
    qbits+=len(z)
    print('actual native density acceptance',cert,'seed hits',len(hits),'elapsed',T,'packet bits',len(z),flush=True)
# Current certificate only has positive actual seed records; no negatives.
F=Fs[0];cbits=0
for w in A:
    e,p,d=compile_portfolio((w,));z,_,_=run_portfolio(e,p,d,(w,),F)
    assert Q.qcheck(e,d,F,Q.mark(w),z,p)
    cbits+=len(z)
assert certificate(F,A,[0,1],2)
assert not certificate(F,A,[1,1],2)
print('actual density physical packets',3,'bits',qbits,'positive seed histories',2,'bits',cbits,flush=True)
# Distinct seed indices, not distinct outputs. An actual duplicate sample
# table (not a theoretically certified PRG) must count both seed indices.
A2=((0,),(0,),(1,),(1,))
assert certificate(Fs[1],A2,[2,3],2)
assert not certificate(Fs[1],A2,[3,3],2)

# Heavy event discovery with actual common parameter and raw Val. Distinct
# parameter a across witnessed tuples; duplicate c0 does not add mass.
cube=tuple(product((0,1),repeat=3));Nmax=24
S=[];G=[];actual=[];events=[];validtests=0
for n in range(1,Nmax+1):
    Sraw=enc([[(0,n&1)],[(2,0),(2,1)]])
    # Every fourth n has disjoint S/conflict first bit; no actual joint hit.
    Fraw=enc([[(0,1-(n&1))],[(2,0),(2,1)]]) if n%4==0 else enc([[(1,1)],[(2,0),(2,1)]])
    S.append(Sraw);G.append(Fraw);good=set()
    for a in cube:
        inS=Q.val(Sraw,Q.mark(a));v=Q.val(Fraw,Q.mark(a));validtests+=2
        if inS and v:
            good.add(a)
            for c0 in range(3):
                events.append((rng.randrange(0,200),n,a,c0))
    if n%4==0:
        assert any(Q.val(Sraw,Q.mark(a)) for a in cube) and any(Q.val(Fraw,Q.mark(a)) for a in cube) and not good
    actual.append(good)
seen=[set() for _ in actual];emitted=set();kt=(1,2)
for _,n,a,c in sorted(events):
    assert Q.val(S[n-1],Q.mark(a)) and Q.val(G[n-1],Q.mark(a))
    seen[n-1].add(a)
    for k in kt:
        threshold=(len(cube)+(n+2)**k-1)//((n+2)**k)
        if len(seen[n-1])>=threshold:
            assert len(actual[n-1])>=threshold
            emitted.add((n,k))
assert seen==actual
assert emitted=={(n,k) for n in range(1,Nmax+1) for k in kt if len(actual[n-1])*(n+2)**k>=len(cube)}
print('actual common-parameter Val checks',validtests,'duplicate conflict records',len(events),'distinct a',sum(map(len,seen)),'heavy rows emitted',len(emitted),flush=True)
# Exact threshold rounding sanity checks for arbitrary rational mass.
for M in range(1,70):
    for c in (1,2,3):
        for n in range(1,21):
            tau=Fraction(1,(n+2)**c);x=3*tau*M/4;ceil=-(-x.numerator//x.denominator)
            for h in range(M+1):assert (h>=ceil)==(Fraction(h,M)>=3*tau/4)
print('positive sample threshold integer rounding schedules',69*3*20,flush=True)
