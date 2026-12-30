from random import Random
from itertools import product
rng=Random(1855)

# Actual Boolean relation on explicit assignments (finite semantic toy only).
# Restrict a formula by intersecting its truth table with chosen genuine unit prefix.
def val(mask, w):return bool((mask>>w)&1)
def search(dec,mask,n):
    if not dec(mask):return None
    residual=mask;w=0
    for b in range(n):
        mask0=sum(1<<x for x in range(1<<n) if (x>>b)&1==0)
        c0=residual&mask0;c1=residual&~mask0
        if dec(c0):residual=c0
        elif dec(c1):residual=c1;w|=1<<b
        else:return None
    return w if val(mask,w) else None

queries=fail_count=rescued=filtered=0
# Exhaust all deciders on the 16 Boolean predicates of two variables.
for decmap in range(1<<16):
    dec=lambda m:bool((decmap>>m)&1)
    # Verified-search errors are genuinely witnessed positive failures, no false YES.
    failed=[]
    for mask in range(16):
        w=search(dec,mask,2);queries+=1
        if w is not None:assert val(mask,w)
        if mask and w is None:
            badw=(mask&-mask).bit_length()-1
            assert val(mask,badw);failed.append((mask,badw))
    direct=all((search(dec,m,2) is not None)==(m!=0) for m in range(16))
    assert direct==(not failed)
    if failed:
        fail_count+=1;first=min(failed);assert val(*first) and search(dec,first[0],2) is None
    if dec(0):
        assert search(dec,0,2) is None;filtered+=1
        if direct:rescued+=1
print('exhaustive 2-variable candidate maps:',1<<16,'predicate checks:',queries,'NP witnessed counterexamples:',fail_count,'false YES on empty filtered:',filtered,'fully correct searchers among those:',rescued)

# Polynomial-scale finite analogues of sigma2 missing response and sigma1 safety.
# Negative certification tables are arbitrary finite relations. Canonical NP picks
# an actual positive/negative overlap; full missing-answer tester selects absent signs.
trials=400;safe_fail=complete_fail=both=0;bounded=0
for _ in range(trials):
    rows=rng.randint(2,60);positive=[];negative=[]
    for i in range(rows):
        positive.append(tuple(j for j in range(8) if rng.randrange(7)==0))
        negative.append(tuple(j for j in range(9) if rng.randrange(8)==0))
    for L in (1,2,4,8,rows):
        idx=range(min(L,rows));safety=[(f,w,c) for f in idx for w in positive[f] for c in negative[f]]
        missing=[f for f in idx if not positive[f] and not negative[f]]
        sf=min(safety) if safety else None;mf=min(missing) if missing else None
        assert (sf is None)==all(not positive[f] or not negative[f] for f in idx)
        assert (mf is None)==all(positive[f] or negative[f] for f in idx)
        if sf is not None:
            i,w,c=sf;assert w in positive[i] and c in negative[i];safe_fail+=1
        if mf is not None:assert not positive[mf] and not negative[mf];complete_fail+=1
        if sf is not None and mf is not None:both+=1
        bounded+=1
print('signed answer fixture stages:',bounded,'safety violations with NP tuple:',safe_fail,'missing-answer Sigma2 choices:',complete_fail,'both kinds:',both)

# Finite open omission selector: polynomial analogue all witnesses under explicit length cap.
checks=0
for _ in range(200):
    allowed=[x for x in range(256) if rng.randrange(13)==0]
    for cap in (1,2,4,8,16,32,64,128,256):
        pick=next((x for x in allowed if x<cap),None)
        assert (pick is not None)==any(x<cap for x in allowed)
        if pick is not None:assert pick in allowed and pick<cap
        checks+=1
print('explicit cap open-witness controls:',checks)
