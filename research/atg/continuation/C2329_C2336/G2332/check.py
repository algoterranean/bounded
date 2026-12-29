"""Actual native essential observations, weighted density and finite calibration.
No implementation/verification of the conditional IW/Umans generator."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from fractions import Fraction
from math import prod,comb
from random import Random
cont=Path(__file__).resolve().parents[2]
src=cont/'C2321_C2328/G2324/check.py';sp={'__file__':str(src)}
exec(src.read_text().split('packets=qbits=')[0],sp)
Q,machine,packet,obs,rawF=(sp[k] for k in ('Q','machine','packet','obs','rawF'))
m=4;d=2;F=rawF(m,d);bits=(1,1,0,1);u=Q.mark((1,)*3);E,ep=machine(bits,False);z=packet(E,ep,F,u);actual=obs(E,F,z);assert actual==bits
assert Q.qcheck(E,u,F,Q.mark((0,)*m),z,ep)
assert not Q.qcheck(E,u,F,Q.mark(actual),z,ep)
native=1;qbits=len(z);raw_checks=0;amplification=0
for q in (3,5,6,8):
    ell=(q-1).bit_length();Q2=1<<ell
    if q in (3,5):
        # finite field point filter, decode true iff coordinate is q-1.
        dec=lambda x:int(x==q-1)
        fac=lambda x:(1-pow((x-(q-1))%q,q-1,q))%q
        phase=lambda a,b:fac(a)*fac(b)%q
        lift=lambda x:(q-1)*x
    else:
        dec=lambda x:x%2
        phase=lambda a,b:(q//2)*a*b%q
        lift=lambda x:x
    seed=tuple(lift(x) for x in actual)
    assert phase(*seed[:2]) and Q.val(F,Q.mark(tuple(dec(x) for x in seed)))
    good=0
    for x in product(range(q),repeat=m):
        val=bool(Q.val(F,Q.mark(tuple(dec(a) for a in x))))
        assert val==bool(phase(*x[:2]));good+=val;raw_checks+=1
    assert good*q**2>=q**m
    hits=0;w=None
    for x in product(range(Q2),repeat=m):
        seed=tuple(a%q for a in x);w0=tuple(dec(a) for a in seed)
        val=bool(Q.val(F,Q.mark(w0)));assert val==bool(phase(*seed[:2]));hits+=val;raw_checks+=1
        if val and w is None:w=w0
    D=2*ell;t=2**D;total=Q2**m
    assert hits*t>=total
    assert 2*(total**t-(total-hits)**t)>=total**t
    amplification+=1
    E2,ep2=machine(bits,True);z2=packet(E2,ep2,F,u,w)
    assert Q.qcheck(E2,u,F,Q.mark((0,)*m),z2,ep2) and Q.qcheck(E2,u,F,Q.mark(actual),z2,ep2)
    native+=1;qbits+=len(z2)
    print('actual q',q,'uniform density',Fraction(good,q**m),'bit alphabet density',Fraction(hits,total),'bound',Fraction(1,t),'actual witness',w,flush=True)
print('genuine historical Q',native,'bits',qbits,'raw ring/bit-space Val comparisons',raw_checks,'exact amplification',amplification,flush=True)
# Random finite group-valued interaction components, arbitrary functions not polynomials.
rng=Random(2332);checks=biased=coarse=0
for qs,Fam in [((2,3,4),[(0,1),(1,2)]),((3,5,2),[(0,),(1,2)]),((2,2,2,3),[(0,1,2),(3,)]),((2,3),[()])]:
    Qmax=max(prod(qs[i] for i in I) for I in Fam)
    ranges=[range(q) for q in qs];tuples=list(product(*ranges))
    for ring in (2,3,4,6,9):
        for _ in range(24):
            tables=[]
            # arbitrary component functions on maximal sets, including constants.
            for I in Fam:
                table={a:rng.randrange(ring) for a in product(*(ranges[i] for i in I))}
                tables.append((I,table))
            def ev(z):return sum(t[tuple(z[i] for i in I)] for I,t in tables)%ring
            support=[z for z in tuples if ev(z)]
            if not support:continue
            assert len(support)*Qmax>=len(tuples);checks+=1
            weights=[[rng.randrange(1,5) for _ in r] for r in ranges]
            eta=[Fraction(min(w),sum(w)) for w in weights]
            mass=sum((prod(Fraction(weights[i][a],sum(weights[i])) for i,a in enumerate(z)) for z in support),Fraction(0))
            assert mass>=min(prod(eta[i] for i in I) for I in Fam);biased+=1
            ell=[(q-1).bit_length() for q in qs]
            D=max(sum(ell[i] for i in I) for I in Fam)
            TB=list(product(*(range(1<<l) for l in ell)))
            count=sum(bool(ev(tuple(a%q for a,q in zip(z,qs)))) for z in TB)
            assert count*(1<<D)>=len(TB);coarse+=1
print('arbitrary finite-group weighted interaction density',checks,'biased product controls',biased,'surjective bit-block controls',coarse,flush=True)
# Universal Hamming family sharpness: construct a nonzero null vector mod2
# for any sampled list shorter than monomial dimension.
def null(rows,m):
    A=list(rows);p=0;piv=[]
    for j in range(m):
        t=next((i for i in range(p,len(A)) if A[i]>>j&1),None)
        if t is None:continue
        A[p],A[t]=A[t],A[p]
        for i in range(len(A)):
            if i!=p and A[i]>>j&1:A[i]^=A[p]
        piv.append(j);p+=1
    free=next(j for j in range(m) if j not in piv);x=1<<free
    for a,j in zip(A,piv):
        if (a&x).bit_count()%2:x|=1<<j
    assert x and all((a&x).bit_count()%2==0 for a in rows)
    return x
nn=0
for r in range(2,8):
    for d in range(1,r):
        mon=[sum(1<<i for i in I) for k in range(d+1) for I in combinations(range(r),k)]
        H=len(mon);assert H==sum(comb(r,k) for k in range(d+1))
        row=lambda z:sum((int(z&I==I)<<i) for i,I in enumerate(mon))
        for _ in range(4):
            pts=rng.sample(range(1<<r),H-1)
            coef=null([row(z) for z in pts],H)
            assert all((row(z)&coef).bit_count()%2==0 for z in pts)
            supp=sum((row(z)&coef).bit_count()%2 for z in range(1<<r))
            assert supp>=2**(r-d);nn+=1
print('nonzero Boolean polynomial vanishing on subdimension lists',nn)
