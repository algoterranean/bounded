"""Finite control: local cut progress and fixed-prefix anti-targeting, not D or native simulation."""
from itertools import product
from random import Random
rng=Random(299)
T0='000'+'010100101'+'011100101'+'001'
T1='000'+'011100101'+'010100101'+'001'
def enc(bits):return ''.join((T1 if b else T0) for b in bits)
def raw(clauses):
    return ''.join('000'+''.join(('011' if neg else '010')+'100'*(i+1)+'101' for i,neg in C)+'001' for C in clauses)
def sat(C,a):return all(any(bool(a[i])^bool(neg) for i,neg in c) for c in C)
checks=stepchecks=prefixchecks=0
for _ in range(640):
    d=rng.randrange(1,5)
    X=[[(rng.randrange(d),rng.randrange(2)) for _ in range(rng.randrange(1,5))] for _ in range(rng.randrange(1,7))]
    L=[[(i if neg else d+i,1) for i,neg in C] for C in X]
    R=[[(i,neg),(d+i,neg)] for i in range(d) for neg in (0,1)]
    vals=list(product((0,1),repeat=2*d))
    seedvals=[a for a in product((0,1),repeat=d) if sat(X,a)]
    S=set(); codehist=[]
    # Same seed prefix, fixed-width mask. Header's seed content irrelevant to test.
    common=enc([1,0,1,1]); old=set()
    for step in range(2*d+1):
        mask=[int(i in S) for i in range(2*d)]
        q=L+[R[i] for i in sorted(S)]
        code=common+enc(mask)+raw(q)
        hlen=len(common)+24*2*d
        assert all(prev[:hlen]!=code[:hlen] for prev in codehist)
        for prev in codehist:
            # Appended tautologies or forced units cannot change old header.
            assert prev[:hlen]!=code[:hlen] and (prev+T0*3)[:hlen]!=code[:hlen]
            prefixchecks+=1
        codehist.append(code)
        for a in seedvals:assert sat(q,a+tuple(1-i for i in a))
        locals=[a for a in vals if sat(q,a)]
        if not locals:
            assert not seedvals; break
        # Deliberately choose incompatible label whenever possible.
        a=next((a for a in locals if not sat(R,a)),locals[0])
        bad=[i for i in range(2*d) if not sat([R[i]],a)]
        if not bad:
            assert sat(X,a[:d]); break
        j=bad[0]
        assert j not in S
        S.add(j); stepchecks+=1
    else:raise AssertionError('strict progress exceeded 2d+1')
    checks+=1
print('R299',checks,stepchecks,prefixchecks)
