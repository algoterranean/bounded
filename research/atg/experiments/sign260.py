"""Finite D260 check of sign-box/backbone equivalence and single-bit counts."""
from itertools import product
from random import Random
rng=Random(260)
checks=0
for trial in range(1200):
    M=1+rng.randrange(4)
    a=tuple(rng.randrange(2) for _ in range(M))
    # each literal = (variable, satisfying bit, free occurrence)
    F=[]
    for _ in range(1+rng.randrange(4)):
        i=rng.randrange(M)
        C=[(i,a[i],rng.randrange(2))]
        for __ in range(rng.randrange(3)):
            C.append((rng.randrange(M),rng.randrange(2),rng.randrange(2)))
        rng.shuffle(C); F.append(C)
    H=[C for C in F if not any(f for _,_,f in C)]
    exposed=[C for C in F if any(f for _,_,f in C) and not any(not f and a[i]==b for i,b,f in C)]
    T={i for C in exposed for i,_,_ in C}
    allvals=list(product((0,1),repeat=M))
    sats=lambda x,cs:all(any(x[i]==b for i,b,_ in C) for C in cs)
    exists=any(sats(x,H) and any(x[i]!=a[i] for i in T) for x in allvals)
    free=[(j,l) for j,C in enumerate(F) for l,(_,_,f) in enumerate(C) if f]
    hasmiss=False
    for signs in product((0,1),repeat=len(free)):
        G=[C.copy() for C in F]
        for (j,l),b in zip(free,signs):
            i,_,f=G[j][l]; G[j][l]=(i,b,f)
        positive=any(sats(x,G) for x in allvals)
        hasmiss |= positive and not sats(a,G)
        checks+=1
    assert hasmiss==exists
    B=set()
    for C in H:
        truenames={i for i,b,_ in C if a[i]==b}
        if len(truenames)==1:
            i=next(iter(truenames))
            if not any(j==i and b!=a[i] for j,b,_ in C): B.add(i)
    for i in range(M):
        b=list(a); b[i]^=1
        assert (not sats(b,H))==(i in B)
    assert len(B)<=len(H)
    if T-B: assert exists
print('D260 sign-box checks:',checks)
