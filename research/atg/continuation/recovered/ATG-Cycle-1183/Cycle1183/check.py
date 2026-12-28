from random import Random
from math import isqrt
r=Random(1183)
checks=0
def it(g,b,k):
    for _ in range(k): b=g(b)
    return b
for _ in range(30000):
    a=r.randrange(2,100)
    b=r.randrange(a,a+100)
    c=r.randrange(2,8)
    d=r.randrange(0,100)
    g=lambda x:c*x+d
    h=lambda x:2*x+1
    k=r.randrange(0,9); j=r.randrange(0,9)
    assert it(g,a,k+j)==it(g,it(g,a,j),k); checks+=1
    assert it(g,a,k)<=it(g,b,k); checks+=1
    assert it(g,a,k)>=2**k*a; checks+=1
    # h <= g + 1, and g( g(x) ) >= h(x)
    assert it(h,a,k)<=it(g,a,2*k); checks+=1
# Each step exponentially growing is fatal at depth two.
for b in range(256,4097,5):
    q=1<<(b//8)
    assert q//8>b; checks+=1 # log_2(2^(q/8)) > b, avoid double exponent materialization
# Subexponential per-step does not by itself imply IC:
# G(b)=2^floor(sqrt(b)) is eventually >=2b and second step >2^b.
for b in range(1024,100000,43):
    e=isqrt(b)
    assert isqrt(1<<e)>b; checks+=1
print(f"{checks:,} finite arithmetic controls passed")
