from pathlib import Path
from math import isqrt
import runpy
old=Path(__file__).resolve().parents[2]/'C2689_C2696/ROOT2695/controls.py'
x=runpy.run_path(str(old)); raw=x['raw']; Q=x['Q']
def code(m,k):return (m+k)**2+m+1
def decode(t):
    if t<1:return None
    s=isqrt(t-1);m=t-1-s*s
    if m>s:return None
    return m,s-m
def nextpad(t):
    m,k=decode(t)
    return code(m,k+1)
n=0
seen=set()
for m in range(128):
    for k in range(128):
        t=code(m,k); assert decode(t)==(m,k) and m<=t
        assert nextpad(t)<=4*t+4 and t not in seen
        seen.add(t);n+=1
print('actual square-shell unary pairing, successor, cutoff checks',n)
# Native historical marked Val relation; genuine fixtures but not hard search.
# Candidate partial finder deliberately leaves finite misses on each positive fiber.
def relation(m):
    b=m.bit_count()%2
    if m%5==0:return raw([[1],[-1]]),None
    return raw([[1 if b else -1]]),[b]
def f(t):
    m,k=decode(t);F,w=relation(m)
    if w is None or k<1+(m*m+3*m)%113:return None
    assert Q.val(F,Q.mark(w));return w
boundaries=[]
for m in range(1,300):
    F,w=relation(m)
    if w is None:
        assert f(code(m,0)) is None;continue
    for k in range(120):
        t=code(m,k);a=f(t);later=f(nextpad(t))
        if a is None and later is not None:
            assert Q.val(F,Q.mark(later))
            boundaries.append(t)
    assert f(code(m,0)) is None and f(code(m,120)) is not None
assert len(boundaries)==len(set(boundaries))==sum(m%5!=0 for m in range(1,300))
print('actual native distinct missed-to-success padding boundary witnesses',len(boundaries))
# Uniform-degree timeout softening: each fixed support test eventually ready.
# Finite test of the diagonal, no claim of an actual asymptotic catalogue.
def diagonal(A,R,N):
    k=0;S=[];timeouts=0;checks=0
    for n in range(N):
        vals=[]
        for i in range(k):
            checks+=1
            if not R(i,n):timeouts+=1;break
            vals.append(A(i,n))
        if len(vals)==k and not any(vals):
            S.append(n);k+=1
    for i in range(10):assert sum(A(i,n) for n in S)<=i+1
    return S,timeouts,checks
for A in [lambda i,n:i==n,lambda i,n:(n+1)%2**(i+1)==2**i,lambda i,n:i<2 and n%2==i]:
    r,t,c=diagonal(A,lambda i,n:n>=(i+2)**2,4096)
    print('timeout-aware greedy supports selected',len(r),'timeouts',t,'queries',c)
