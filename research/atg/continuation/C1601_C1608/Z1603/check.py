from itertools import product
from fractions import Fraction
from math import isqrt
# This fixture checks actual raw clause semantics, not a secure permutation or native compilation.
def perm(x):
    # invertible triangular XOR transform; complete assignment includes all deterministic gates.
    return tuple(x[i]^x[i+1] for i in range(len(x)-1))+(x[-1],)
def cnf(y):
    n=len(y); C=[]
    for i in range(n-1):
        a,b,z=i+1,i+2,n+i+1
        for av,bv,zv in product((0,1),repeat=3):
            if zv!=av^bv:
                C.append(tuple(v if bit==0 else -v for v,bit in ((a,av),(b,bv),(z,zv))))
        C.append((z if y[i] else -z,))
    C.append((n if y[-1] else -n,))
    return tuple(C)
def val(C,x):
    return all(any(x[abs(l)-1]==int(l>0) for l in clause) for clause in C)
def marked(x):
    return (1,)+x
def checkmark(C,w):
    return bool(w and w[0]==1 and val(C,w[1:]))
raws=cells=traps=0
for n in range(2,7):
    for y in product((0,1),repeat=n):
        F=cnf(y)
        sols=[]
        for a in product((0,1),repeat=2*n-1):
            if val(F,a):sols.append(a)
            cells+=1
        assert len(sols)==1 and perm(sols[0][:n])==y
        raws+=1
        # Actual finite source query semantics with stipulated NO first answer.
        invalid=(0,)+(0,)*(2*n-1)
        assert not checkmark(F,invalid)
        # The final source has a prescribed bounded record-size budget, not an actual record.
        def recover(cap):
            for k,x in enumerate(product((0,1),repeat=n)):
                if k>=cap:return invalid
                if perm(x)==y:return marked(x+y[:-1])
            return invalid
        assert not checkmark(F,recover(0))
        w=recover(1<<n)
        assert checkmark(F,w)
        assert F==cnf(y) # literal same key
        # Distinct legal contradictory dummy keys with explicit raw header.
        for j in range(1,4):
            D=((1,),(-1,))+tuple((1,-1) for _ in range(j))
            assert D!=F and not any(val(D,(b,)) for b in (0,1))
        traps+=1
recurrences=0
for c in range(2,80):
    for logd in range(2,30):
        L=c*logd
        for j in range(1,8):
            assert L >= (c//2)**(j-1)*c*logd
            nextL=c*(L-1) # log record lower bound from exhaustive tick count
            assert c*L<=2*nextL
            L=nextL
            recurrences+=1
# Exact rational exponent regimes; use rational comparisons not giant actual records.
regimes=0
for eps in (Fraction(1,10),Fraction(1,3),Fraction(2,3),Fraction(9,10)):
    j=int(1/eps)+1
    for r0 in (1,2,5,10):
        r=j+1+r0;delta=Fraction(1,2*(r+1))
        alpha=(delta/eps+j*delta)/2
        assert delta*r<1 and delta<eps*alpha and alpha<j*delta<1
        regimes+=1
print('actual CNF unique preimage raw keys',raws,'truth cells',cells,'abstract marked delayed replay controls',traps)
print('symbolic tick-log recurrence controls',recurrences,'rational asymptotic parameter regimes',regimes)
