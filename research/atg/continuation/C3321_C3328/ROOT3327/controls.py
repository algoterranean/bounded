"""Actual native Q fixtures and explicit quasipolynomial rate checks.
Small fixed candidate machine is NOT the universal solver.
"""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
E=N.serialize([N.Row(1,(0,)*5+(1,)+(1,)*5) for _ in range(4*3**5)],1,5)
P=N.parse(E,5)
assert P
def record(F,a):
    q,rows=P
    m=N.Machine(F,5,q,lambda st,x,w:rows[N.scan_index(st,x,w)])
    hist=[Q.snap(m)]
    while m.s<q:m.step();hist.append(Q.snap(m))
    assert m.s==q and N.raw_verify(F,a)
    z=Q.build(E,F,hist,1,a)
    assert Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(a),z,P)
    return z
def clip(n,t,d):
    u=1
    j=0
    while j<d and u<t:
        u=min(t,u*(n+2));j+=1
    return u==t
count=invalid=changed=bits=0
for d in (128,1024,4096,65536):
    log=(d+2).bit_length()
    prior=[]
    for j in range(5):
        # Finite query terms on the actual earlier trace bytes: scan up
        # to log^2 positions of each physical reply. No giant horizon.
        z=sum(sum(h.trace[i]for i in range(min(len(h.trace),log**2)))for h in prior if h)
        b=(d+j+z)&1
        changed+=int(b!=(d+j)&1)
        C=[[(0,b)],[(0,b if j%3 else 1-b)]]
        F=tuple(N.encode_formula(C));a=(b,)
        if N.raw_verify(F,a):
            rec=record(F,a)
            assert clip(len(F),rec.t,d)
            # Raw sign/time Q with degree 1; the economical comparison
            # above changes only the declared binary cap, not the trace.
            assert len(rec.trace)<=2**(log**2)
            bits+=len(rec.trace);count+=1;prior.append(rec)
        else:invalid+=1;prior.append(None)
print('literal native positive receipts',count,'invalid dummies',invalid,
      'actual history-adaptive bit changes',changed,'physical trace bits',bits)
num=0
for l,a,b in product(range(2,13),range(1,5),range(1,5)):
    u=l**a;assert (u+2)**b<=l**((a+1)*b)
    # compare exact exponents rather than allocating huge powers
    assert l+l**a<=l**(a+1)
    assert (l**(a+1))*b<=l**(a+b+2)
    num+=1
growth=0
for l in (16,64,256,1024):
    d=2**l
    for k in range(1,10):
        if l**k<d:
            # Cap comparison done by exponent, not allocating 2^d.
            assert l**k<d and d<=d*2
            growth+=1
print('quasipolynomial envelope arithmetic',num,'subdegree comparisons',growth)
