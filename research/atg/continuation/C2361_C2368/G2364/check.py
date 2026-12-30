"""Actual tagged raw, long synthetic parameter density, same-a collision and native Q."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Fr
from collections import Counter
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def code(n):
    p=tuple(map(int,bin(n)[2:]));return (1,)*len(p)+(0,)+p
def tag(n):
    t=code(1)+code(n);assert len(t)<=10
    return t+(0,)*(10-len(t))
def decode(x):
    p=0;vals=[]
    for _ in range(2):
        k=0
        while p<len(x) and x[p]==1:k+=1;p+=1
        assert p<len(x) and x[p]==0 and k;p+=1
        v=x[p:p+k];assert len(v)==k and (k==1 or v[0]);p+=k
        vals.append(sum(z<<(k-1-i) for i,z in enumerate(v)))
    assert not any(x[p:]);return vals
m=100
def raw(n,a):
    # Tag and actual first parameter bit both constrain this raw. Width exact m.
    return Q.mark(N.encode_formula(tuple(((i,b),) for i,b in enumerate(tag(n)+(a[0],)))+(((m-1,0),(m-1,1)),)))
def mask(n,a):return a[3]==1 and n!=4
def candidate(n,a,j=0,z=None):
    good=a[1]==1 and (a[2]==1 if j==0 else True)
    tail=0
    if z is not None:good=good and z[0]==1;tail=z[1]
    return tag(n)+(a[0] if good else 1-a[0],tail)+(0,)*(m-12)
rng=random.Random(2364);pats=list(product((0,1),repeat=4));tails=[(0,)*56,(1,)*56,tuple(rng.randrange(2) for _ in range(56))]
rawchecks=pairchecks=cross=0;heavy=[];retained=[]
for n in range(1,5):
    assert decode(tag(n))==[1,n]
    for j in (0,1):
        success=0;joint=0;kappa=Fr(0)
        for p in pats:
            a=p+tails[0];F=raw(n,a);w=candidate(n,a,j)
            good=mask(n,a) and Q.val(F,Q.mark(w))
            expected=mask(n,a) and p[1] and (p[2] or j==1)
            assert good==bool(expected);success+=good
            for tail in tails:
                aa=p+tail
                assert len(aa)==60 and raw(n,aa)==F and candidate(n,aa,j)==w and mask(n,aa)==mask(n,a)
                assert bool(Q.val(raw(n,aa),Q.mark(candidate(n,aa,j))))==bool(p[1] and (p[2] or j==1))
                rawchecks+=1
            if good:
                assert decode(w[:10])==[1,n]
                # Never cross raw parameters with different first-bit values.
                aa=(1-a[0],)+a[1:]
                assert not Q.val(raw(n,aa),Q.mark(w));cross+=1
            Y=[]
            for z in product((0,1),repeat=2):
                w=candidate(n,a,j,z)
                ok=mask(n,a) and Q.val(F,Q.mark(w));Y.append(w if ok else None);rawchecks+=1
                if ok:assert decode(w[:10])==[1,n]
            joint+=sum(w is not None for w in Y)
            C=Counter(w for w in Y if w is not None)
            pc=sum((Fr(v,4)**2 for v in C.values()),Fr(0))
            eq=sum(x is not None and x==y for x,y in product(Y,repeat=2))
            assert pc==Fr(eq,16);pairchecks+=16
            kappa+=pc/len(pats)
        mu=Fr(success,16);nu=Fr(joint,64)
        assert kappa<=nu and nu==mu/2 and kappa==mu/8
        # Representative finite calibration using explicit four-coordinate factors;
        # not actual PRG under unproved H.
        if mu>=Fr(1,(n+2)**2):
            heavy.append((n,j))
            a=next(p+tails[0] for p in pats if mask(n,p+tails[0]) and Q.val(raw(n,p+tails[0]),Q.mark(candidate(n,p+tails[0],j))))
            x=candidate(n,a,j);retained.append((n,x))
        print('actual tag n',n,'row',j,'parameter bits',60,'target bits',m,'joint Val density',mu,'extra-seed joint',nu,'same-a collision',kappa,flush=True)
distinct={}
for n,x in retained:assert decode(x[:10])==[1,n];distinct.setdefault(n,x)
assert len(set(distinct.values()))==len(distinct)
idx=7;capital=Fr(2**len(distinct),2**idx);assert capital<=1
print('actual raw comparisons',rawchecks,'same-a pair checks',pairchecks,'invalid cross-parameter checks',cross,'heavy rows',len(heavy),'distinct tagged lengths',len(distinct),'toy account',capital,flush=True)
# Actual full native packets for one retrieved genuine tuple.
n=2;a=(1,1,1,1)+(0,)*56;F=raw(n,a);w=candidate(n,a);assert Q.val(F,Q.mark(w))
packets=bits=0
for yes in (False,True):
    rows=tuple(N.Row(1 if yes else 2,(0,)*5+(1,)+(1,)*5) for _ in range(972))
    E=N.serialize(rows,1,5);ep=N.parse(E,5);u=Q.mark((1,))
    M=N.Machine(Q.unmark(F),5,1,lambda s,a,z:rows[N.scan_index(s,a,z)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=Q.packet(P.build(E,Q.unmark(F),hist,1,w if yes else None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    assert bool(Q.qcheck(E,u,F,Q.mark(w),z,ep))==yes
    packets+=1;bits+=len(z)
print('actual historical native tagged NO/YES packets',packets,'bits',bits,flush=True)
# Effective NMH horizon and account cap arithmetic, finite checks only.
checks=0
for a,b in ((1,2),(2,3),(1,5)):
    r=b//a+1
    for C in range(1,12):
        L=(2*C+1)**b
        assert (L**r)**a>(C*(1+L))**b;checks+=1
print('exact log-power Kt threshold checks',checks)
