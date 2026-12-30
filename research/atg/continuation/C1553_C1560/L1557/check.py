from itertools import product
N=0
# A toy total relation on the exact binary initial segments; each x requires a
# private witness with a parity bit and an extra free bit.
def word(m,x): return (m,x)
def keys(m): return [(k,x) for k in range(m+1) for x in range(1<<k)]
def valid(key,w): return w[0]==(key[1].bit_count()%2) and w[1] in (0,1)
def table(m,seed): return {k:(k[1].bit_count()%2,(seed+k[0]+k[1])%2) for k in keys(m)}
def verifies(m,t): return set(t)==set(keys(m)) and all(valid(k,v) for k,v in t.items())
for m in range(1,8):
    lo,hi=1<<m,1<<(m+1)
    for good in range(lo,hi):
        candidates={n:table(m,n) for n in range(lo,good+1)}
        for n in range(lo,good): candidates[n][(0,0)]=(1,0)
        selected=next(n for n,t in candidates.items() if verifies(m,t))
        assert selected==good
        assert all(valid(k,candidates[selected][k]) for k in keys(m))
        N+=1
print('bucket first-valid products:',N)
N=0
# Negative local flag without cert always passes the weakened verifier.
for k in range(1,10):
    for truth in product((0,1),repeat=k):
        flags=(0,)*k
        assert all((not f) or t for f,t in zip(flags,truth))
        if any(truth): assert flags!=truth
        N+=1
print('unguarded negative flag countercontrols:',N)
