"""Finite arithmetic controls for E517 unsigned forward differences.
This tests coefficient manipulations, not EF checking or PV proofs."""
from math import comb, factorial, prod
from itertools import product

def coef(v):
    a=[1]
    for x in v:
        a=[(a[j] if j<len(a) else 0)+x*(a[j-1] if j else 0)
           for j in range(len(a)+1)]
    return a

def val(a,t): return sum(x*t**j for j,x in enumerate(a))

def delta(a):
    return [sum(comb(k,j)*a[k] for k in range(j+1,len(a)))
            for j in range(len(a)-1)]

steps=leading=lists=eqs=0
for d in range(6):
    for a in product(range(3), repeat=d+1):
        f=list(a)
        for k in range(d):
            g=delta(f)
            for t in (0,1,5):
                assert val(f,t+1)==val(f,t)+val(g,t)
                steps+=1
            f=g
        assert f==[factorial(d)*a[-1]]
        leading+=1

for r,m in ((1,5),(2,4),(3,3)):
    R=1<<r; seen={}
    for x in product(range(R),repeat=m):
        e=coef(x); f=tuple(prod(R+j-a for a in x) for j in range(m))
        if f in seen:
            y=seen[f]; g=coef(y)
            U=[(e[j] if j%2==0 else g[j]) for j in range(m,-1,-1)]
            V=[(g[j] if j%2==0 else e[j]) for j in range(m,-1,-1)]
            assert U[-1]==V[-1]==1
            U.pop(); V.pop()
            for d in range(m-1,-1,-1):
                assert all(val(U,R+j)==val(V,R+j) for j in range(d+1))
                A=U[:]; B=V[:]
                for _ in range(d):
                    A=delta(A); B=delta(B)
                assert A==B and A==[factorial(d)*U[-1]]
                assert U.pop()==V.pop()
            assert e==g and sorted(x)==sorted(y)
            eqs+=1
        else: seen[f]=x
        lists+=1
print(f"arrays={leading} forward_difference_checks={steps} lists={lists} fingerprint_equalities={eqs}")
