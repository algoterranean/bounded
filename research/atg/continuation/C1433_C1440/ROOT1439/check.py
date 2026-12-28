from fractions import Fraction
from itertools import product
from random import Random
from collections import Counter
from math import prod
rng=Random(1439); cases=0; scales=0; mods=0
for n in range(1,6):
    M=2**n; Q=[0]+[n+1]*M
    for s in range(M+1):
        T=[0]+[1]*s+[n+1]*(M-s)
        Z=lambda D:sum((Fraction(1,2)**a for a in D),Fraction(0))
        zt,zq=Z(T),Z(Q)
        assert zq==Fraction(3,2)
        assert (zt==zq if s==0 else zt/zq>=Fraction(7,6)); cases+=1
        ct=Counter({0:1}); cq=Counter({0:1})
        for N in range(1,9):
            def power_step(A,B):
                C=Counter()
                for a,m in A.items():
                    for b,k in B.items(): C[a+b]+=m*k
                return C
            ct=power_step(ct,Counter(T)); cq=power_step(cq,Counter(Q))
            weighted=lambda C:sum((c*Fraction(1,2)**a for a,c in C.items()),Fraction(0))
            prec=lambda C,k:sum(c for a,c in C.items() if a<k)
            for C,z in [(ct,zt),(cq,zq)]:
                assert weighted(C)==z**N
                m=max(C); assert sum((Fraction(1,2)**k*prec(C,k) for k in range(1,m+1)),Fraction(0))+Fraction(1,2)**m*sum(C.values())==weighted(C); scales+=1
            assert (weighted(ct)/weighted(cq)==1 if s==0 else weighted(ct)/weighted(cq)>=Fraction(7,6)**N)
            for p in (2,3,5):
                for q in (2,3,5,7):
                    assert sum(c for a,c in ct.items() if pow(p,a,q))==sum(c for a,c in cq.items() if pow(p,a,q)); mods+=1
print(f'{cases} witness-count gaps, {scales} power/precision identities, {mods} all-field endpoint comparisons')
# Constant-additive rounding from the external exact supremum formula.
roundchecks=0
for n in range(1,25):
    M=2**n
    f=lambda t:(t-t**(n+1))/(1+M*t**(n+1))
    sign=lambda t:1-(n+1)*t**n-n*M*t**(n+1)
    lo=Fraction(0); hi=Fraction(1)
    for _ in range(4*n+30):
        t=(lo+hi)/2
        if sign(t)>0: lo=t
        else: hi=t
    c=f((lo+hi)/2); assert c>=Fraction(1,6)-Fraction(1,48*M)
    for s in (0,1,M//2,M):
        for er in (-Fraction(1,48),Fraction(1,48)):
            for ec in (-Fraction(1,48*M),Fraction(1,48*M)):
                approx=(s*c+er)/(c+ec)
                assert abs(approx-s)<Fraction(1,2); roundchecks+=1
print(f'{roundchecks} exact rational counting-rounding checks')
