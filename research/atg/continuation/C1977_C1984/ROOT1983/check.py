"""Small finite controls for dense mismatch and genuine range-prefix timeout. No derandomization or nonstandard model simulation."""
from itertools import product
import random
rng=random.Random(1983)
def bits(x,n):return tuple((x>>(n-1-i))&1 for i in range(n))
def cnf(g,y,p,n):
    # exact CNF preimage predicate by forbidding every wrong output assignment
    return [((i+1 if b else -(i+1)),) for i,b in enumerate(p)]+[
        tuple(-(i+1) if b else i+1 for i,b in enumerate(bits(x,n)))
        for x,z in enumerate(g) if z!=y]
def val(f,w):return all(any(w[abs(i)-1]==(i>0) for i in c) for c in f)
def replay(f,n,b):
    for t,w in enumerate(product((0,1),repeat=n),1):
        if t>b:return None,t
        if val(f,w):return True,t
    return False,2**n
def inv(g,y,n,b):
    p=()
    for i in range(n):
        f=cnf(g,y,p+(0,),n)
        v,t=replay(f,n,b)
        if v is None:return None,(f,t)
        p+= (0 if v else 1,)
    x=0
    for bit in p:x=2*x+bit
    return (x if g[x]==y else None),None
mismatch=range_trials=timeouts=0
for n in (1,2,3,4):
    for _ in range(40):
        g=[rng.randrange(2**(2*n)) for _ in range(2**n)]
        s=[rng.randrange(2**n) for _ in range(2**(2*n))]
        bad=[y for y in range(len(s)) if g[s[y]]!=y]
        assert len(bad)>=2**(2*n)-2**n
        mismatch+=len(bad)
        for y in set(g):
            for fuel in range(0,2**n+1):
                x,failure=inv(g,y,n,fuel)
                if x is None:
                    assert failure is not None
                    f,t=failure
                    assert t>fuel
                    v2,actual=replay(f,n,2**n)
                    assert actual>fuel
                    timeouts+=1
                else:assert g[x]==y
                range_trials+=1
print(dict(dense_mismatch_count=mismatch,actual_range_prefix_trials=range_trials,genuine_timeouts=timeouts))
