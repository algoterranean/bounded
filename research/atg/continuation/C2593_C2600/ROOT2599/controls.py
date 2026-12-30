"""Finite oracle-circuit controls: intentionally not standard native CNFs.
One singleton query F_{r,m}(x)=A(r,m,x). Singleton residual is the same query
with a fixed tag; lift is identity on x (plus tag when encoded)."""
import random
from collections import Counter

rng = random.Random(2599)
counts=Counter()

class Oracle:
    def __init__(self, positives, perms):
        self.positives=set(positives); self.perms=perms; self.trace=[]
    def query(self, r,m,x):
        self.trace.append((r,m,x))
        return (r,m,x) in self.positives
    def perm(self, n,x):
        return self.perms[n][x]

def producer(o,r,m,p,seed):
    """Deterministic finite recipe, adaptive gate queries plus explicit receipt."""
    rr=random.Random(seed+p*196613)
    qcnt=rr.randrange(1, 17)
    x=rr.randrange(1<<m)
    for i in range(qcnt):
        if o.query(r,m,x):
            return ('yes', x, None)
        x=(x+o.perm(5,(x+i)%32)+p+1)%(1<<m)
    # Some invalid claim, some negative receipt; proof checker makes final decision.
    mode=rr.randrange(5)
    if mode==0: return ('yes', x, None)
    if mode==1: return ('invalid', None,None)
    return ('no',None,(x, mode, p))

def checked(o,r,m,p,seed,checker):
    sign,w,c=producer(o,r,m,p,seed)
    if sign=='yes':
        return (o.query(r,m,w),'yes',w,c)
    if sign!='no': return (False,sign,w,c)
    x,mode,p=c
    # Adaptive checker, fixed by external index; actual negative claim requires its acceptance.
    if checker==0:
        # Small-scale sound exhaustive checker; negative accepted only on empty slice.
        safe = not any(o.query(r,m,z) for z in range(1<<m))
        return (safe, sign,w,c)
    s=0
    for j in range(checker+1):
        z=(x+13*j+p+o.perm(5,(x+j)%32))%(1<<m)
        s+=o.query(r,m,z)
    return ((s==0 and (mode+checker+p)%3!=0), sign,w,c)

def prefix(o,r,m,k,seed,checker):
    results=[]
    for j in range(k+1):
        out=checked(o,r,m,j,seed,checker)
        results.append(out)
        if out[0]: return j,results
    return None,results

def fresh(trace,r,m):
    A={x for a,b,x in trace if (a,b)==(r,m)}
    # First |A|+1 candidates guaranteed to find an unqueried address when |A|<2**m.
    return next((x for x in range(len(A)+1) if x not in A and x<1<<m), None)

perms={5:rng.sample(range(32),32)}
for t in range(1000):
    r=t%9; m=rng.randrange(8,15); k=rng.randrange(1,18); seed=rng.randrange(1<<30)
    checker=1+t%5
    prev={(r,(m+1)%15, rng.randrange(1<<((m+1)%15))) for _ in range(2)}
    # start target slice genuinely empty, while background can be nontrivial
    zero=Oracle(prev,perms)
    j,tmp=prefix(zero,r,m,k,seed,checker)
    if j is None:
        assert not any(x[0] for x in tmp); counts['no_success_stages']+=1
        continue
    assert tmp[-1][1]=='no'
    x=fresh(zero.trace,r,m)
    assert x is not None and (r,m,x) not in zero.trace
    final=Oracle(prev|{(r,m,x)},perms)
    j2,tmp2=prefix(final,r,m,j,seed,checker)
    assert j2==j and tmp2==tmp and final.trace==zero.trace
    # Fixed W_j reconstructs candidate solely from current oracle prefix.
    w=fresh(final.trace,r,m); assert w==x and final.query(r,m,w)
    # Exact residual accepted with genuine witness. For every earlier producer
    # failure remains, and selected producer now yields an unsafe accepted NO.
    assert all(not a[0] for a in tmp2[:-1]) and tmp2[-1][0]
    counts['accepted_no_flips']+=1; counts['prefix_results']+=len(tmp)
    counts['preserved_queries']+=len(zero.trace)
    counts['reconstructed_witnesses']+=1
# An actually sound exhaustive checker queries every possible address, so there
# cannot be a fresh flip. This fixture deliberately exceeds oracle stage budget.
for m in range(3,9):
    o=Oracle(set(),perms)
    for x in range(1<<m): assert not o.query(0,m,x)
    assert fresh(o.trace,0,m) is None
    counts['exhaustive_no_fresh_controls']+=1
print(dict(counts))
assert counts['accepted_no_flips']>500
