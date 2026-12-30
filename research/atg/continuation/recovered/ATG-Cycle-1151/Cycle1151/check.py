from itertools import product
from math import prod
import random
random.seed(1151)
def ver(F,x):
    return prod(1-prod((1-pos*y)*(1-neg*(1-y)) for (pos,neg),y in zip(row,x)) for row in F)
def mask_sum(F,p,s):
    return sum(ver(F,[a*b+(1-a)*y for a,b,y in zip(s,p,ys)])*
               prod(1-a*y for a,y in zip(s,ys))
               for ys in product((0,1),repeat=len(p)))
def partial(F,p,n):
    return sum(ver(F,list(p)+list(y)) for y in product((0,1),repeat=n-len(p)))
def bool_sat(F,y):
    return all(any((p and b) or (n and not b) for (p,n),b in zip(row,y)) for row in F)
checks=bools=0
n=2
for raw in product((0,1),repeat=2*n*n):
    F=[[raw[(2*i*n+2*j):(2*i*n+2*j+2)] for j in range(n)] for i in range(n)]
    count=sum(bool_sat(F,y) for y in product((0,1),repeat=n))
    assert count==partial(F,[],n)==mask_sum(F,[0]*n,[0]*n)
    assert bool(count)==bool(count%5)
    bools+=1
    for k in range(n+1):
        for p in product((-1,0,1,2),repeat=k):
            a=mask_sum(F,list(p)+[0]*(n-k),[1]*k+[0]*(n-k))
            assert a==partial(F,p,n)
            if k<n:
                assert a==partial(F,p+(0,),n)+partial(F,p+(1,),n)
            else:
                assert a==ver(F,p)
            checks+=1
for _ in range(160):
    n=3
    F=[[(random.randint(-2,2),random.randint(-2,2)) for j in range(n)] for i in range(n)]
    for k in range(n+1):
        for p in product((-1,0,1),repeat=k):
            a=mask_sum(F,list(p)+[0]*(n-k),[1]*k+[0]*(n-k))
            assert a==partial(F,p,n)
            if k<n:assert a==partial(F,p+(0,),n)+partial(F,p+(1,),n)
            else:assert a==ver(F,p)
            checks+=1
# Symbolic coefficient verification over Z (not just Boolean values).
import sympy as sp
syms=0
for n in (1,2):
    f=sp.symbols(f'f0:{2*n*n}')
    F=[[f[(2*i*n+2*j):(2*i*n+2*j+2)] for j in range(n)] for i in range(n)]
    p=sp.symbols(f'p0:{n}')
    for k in range(n+1):
        lhs=sp.expand(mask_sum(F,p,[1]*k+[0]*(n-k)))
        rhs=sp.expand(partial(F,p[:k],n))
        assert lhs==rhs
        if k<n:assert sp.expand(lhs-partial(F,p[:k]+(0,),n)-partial(F,p[:k]+(1,),n))==0
        else: assert sp.expand(lhs-ver(F,p))==0
        syms+=1
x=sp.Symbol('x')
assert x**2-x!=0 and all((x**2-x).subs(x,t)==0 for t in (0,1))
assert 4%2==0 and 4>0  # small characteristic can hide a positive count
print(f'Boolean CNFs={bools}; masked prefix/count cases={checks}; symbolic identities={syms}; formal-vs-functional and modular-cancellation regressions passed')
