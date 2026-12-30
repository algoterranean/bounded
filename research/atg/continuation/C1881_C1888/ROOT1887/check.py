from itertools import product
from random import Random
rng=Random(1887)

def valid(F,w):
    return all(any(bool(w[abs(l)-1])==(l>0) for l in C) for C in F)

def select(F,n):
    # Toy standard truth oracle / least selector (enumerative, not general FP^NP implementation).
    return next((w for w in product((0,1),repeat=n) if valid(F,w)),None)

def negative_checker(q,F):
    # Toy exact open membership in supplied record table, intentionally may be unsafe.
    return F in q

def roster_test(q,Fs,n):
    for F in Fs:
        w=select(F,n)
        if w is not None and negative_checker(q,F):
            return ('unsafe',F,w)
    for F in Fs:
        if select(F,n) is None and not negative_checker(q,F):
            return ('missing',F,None)
    return ('ok',None,None)

safety=missing=ok=least=mask=0
for _ in range(800):
    n=rng.randrange(1,5)
    Fs=tuple(tuple(tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(4)))
                  for _ in range(rng.randrange(7))) for _ in range(rng.randrange(1,8)))
    q={F for F in Fs if rng.randrange(2)}
    result,F,w=roster_test(q,Fs,n)
    may_bad=any(negative_checker(q,G) and select(G,n) is not None for G in Fs)
    may_missing=any(not negative_checker(q,G) and select(G,n) is None for G in Fs)
    if result=='unsafe':
        assert may_bad and F in Fs and negative_checker(q,F) and valid(F,w)
        safety+=1
    elif result=='missing':
        assert not may_bad and may_missing and F in Fs and select(F,n) is None and not negative_checker(q,F)
        missing+=1
    else:
        assert not may_bad and not may_missing
        ok+=1
    for G in Fs:
        z=select(G,n)
        if z is not None:
            assert valid(G,z) and all(not valid(G,v) for v in product((0,1),repeat=n) if v<z)
            least+=1
for _ in range(700):
    t=rng.getrandbits(rng.randrange(200))
    a=[t>>i for i in range(t.bit_length(),-1,-1)]
    assert a[0]==0 and a[-1]==t and all(x==y//2 for x,y in zip(a,a[1:]))
    if len(a)>1:
        truth=[rng.randrange(2) for _ in a];truth[0],truth[-1]=1,0
        i=next(i for i in range(len(a)-1) if truth[i] and not truth[i+1])
        assert a[i+1]//2==a[i]
    mask+=1
print('PASS',safety,'actual unsafe pairs;',missing,'missing both;',ok,'feasible rosters;',least,'least raw witnesses;',mask,'ancestor masks')
