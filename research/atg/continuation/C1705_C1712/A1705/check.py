from itertools import product
from random import Random
rng=Random(1705)
def bits(n):return list(product((0,1),repeat=n))
def val(F,w):return all(any(w[j]==b for j,b in C) for C in F)
def raw(F):
    z=[]
    for C in F:
        z+=[0,0,0]
        for j,b in C:z += [0,1,0 if b else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return z+[1]
def disj(Fs,n):
    k=len(Fs);G=[[(i,1)for i in range(k)]]
    G += [[(i,0),(j,0)]for i in range(k)for j in range(i+1,k)]
    for i,F in enumerate(Fs):
        G += [[(i,0)]+[(k+n*i+j,b)for j,b in C]for C in F]
    return G
def lift_or(Fs,n,i,w):
    k=len(Fs);return tuple(j==i for j in range(k))+tuple(b for j in range(k)for b in (w if j==i else (0,)*n))
def ctrl(B,sign):
    m=len(sign)
    return [[(i,1-b)for i,b in enumerate(s)]for s in bits(m)if not B[s]]+[[(i,0)]for i,b in enumerate(sign)if not b]
def guarded(Fs,B,n):
    m=len(Fs);F=[[(i,1-b)for i,b in enumerate(s)]for s in bits(m)if not B[s]]
    for i,G in enumerate(Fs):F += [[(i,0)]+[(m+i*n+j,b)for j,b in C]for C in G]
    return F
# Complete small explicit resolution proof from truth table, each derived
# clause verified against input weakening or two parents.
def checked_res(F,m):
    lines=[frozenset(c)for c in F]; current=[];proofs=0
    for w in bits(m):
        idx=next(i for i,c in enumerate(F)if not val([c],w))
        block=frozenset((i,1-b)for i,b in enumerate(w))
        assert lines[idx]<=block
        current.append(len(lines));lines.append(block);proofs+=1
    for j in range(m-1,-1,-1):
        nxt=[]
        for l,r in zip(current[::2],current[1::2]):
            a,b=lines[l],lines[r]
            assert (j,1) in a and (j,0) in b
            z=(a-{(j,1)}) | (b-{(j,0)})
            assert len(z)==j
            nxt.append(len(lines));lines.append(z);proofs+=1
        current=nxt
    assert lines[current[0]]==frozenset()
    return proofs
rows=negative=positive=lifts=proofs=forgeries=0
for m in range(2,7):
 for _ in range(100):
    n=2
    Fs=[[[ (rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(3)) ] for _ in range(3)] for _ in range(m)]
    witnesses=[next((w for w in bits(n)if val(F,w)),None)for F in Fs]
    sign=[w is not None for w in witnesses]
    B={s:bool(rng.randrange(2)) for s in bits(m)}
    F=guarded(Fs,B,n);C=ctrl(B,sign);assert raw(F)[-1]==1 and raw(C)[-1]==1
    yes=[s for s in bits(m)if val(C,s)]
    assert bool(yes)==any(B[s] and all(not s[i] or sign[i]for i in range(m))for s in bits(m))
    if yes:
        s=yes[0]
        w=s+tuple(b for i in range(m)for b in (witnesses[i]if s[i]else (0,0)))
        assert val(F,w);positive+=1
    else:
        proofs+=checked_res(C,m);negative+=1
    # Intentionally erroneous flag fixture: each selected positive component
    # falsely marked negative has an independently valid projection into shared OR.
    for i in range(m):
        if witnesses[i] is not None:
            catalog=[Fs[i]]+[Fs[j]for j in range(m)if not sign[j]]
            G=disj(catalog,n)
            w=lift_or(catalog,n,0,witnesses[i])
            assert val(G,w)
            assert raw(G)[-1]==1;lifts+=1
    rows+=1
print('raw control windows',rows,'positive lifts',positive,'negative control proofs',negative,'checked resolution/weakening steps',proofs,'shared OR projection fixtures',lifts)
