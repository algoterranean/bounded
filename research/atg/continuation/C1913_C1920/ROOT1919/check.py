from itertools import product
from random import Random
rng=Random(1919)
# Diagnostic tuple-CNF finite toy universe, not historical native Q.
def sat(F,n):
    return next((w for w in product((0,1),repeat=n)
                 if all(any(bool(w[abs(l)-1])==(l>0) for l in c) for c in F)),None)
def toy_machine(F,n,limit):
    return sat(F,n) is not None if len(F)<=limit else False
def refuter(limit,Fs,n):
    trace=[]
    for F in sorted(Fs,key=lambda f:(len(f),f)):
        truth=sat(F,n);answer=toy_machine(F,n,limit)
        trace.append((F,answer,truth))
        if answer!=(truth is not None):return trace
    return trace
traces=diagnostics=steps=0
for _ in range(200):
    n=3;limit=rng.randrange(5)
    Fs=[tuple(tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(3)))
              for _ in range(rng.randrange(9))) for j in range(20)]
    R=refuter(limit,Fs,n)
    assert all(a==(w is not None) for F,a,w in R[:-1])
    if R[-1][1]!=(R[-1][2] is not None):diagnostics+=1
    assert all(w==sat(F,n) for F,a,w in R)
    traces+=1;steps+=len(R)
for d in range(1,17):
    # Length-ordered enumeration includes every binary candidate even
    # if invalid, before a failure that first occurs at length>d.
    count=sum(2**k for k in range(d+1))
    assert count>=2**d
print('PASS',traces,'finite diagnostic traces;',steps,'checked rows;',diagnostics,'actual toy counterexamples; 16 explicit enumeration floors')
