"""Finite causal-core check for R292b; not a native splice simulator."""
from random import Random
from itertools import product
rng=Random(292)
checks=partial=0
for _ in range(950):
    m=rng.randrange(1,5)
    G=[[ (rng.randrange(m),rng.randrange(2),rng.randrange(2)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))]
    y=rng.choice(list(product((0,1),repeat=m)))
    V=list(product((0,1),repeat=m))
    def sat(C,c):return all(any(bool(c[i])^bool(neg) for i,neg,_ in cl) for cl in C)
    K=[cl for cl in G if not any(free for _,_,free in cl)]
    KC=[c for c in V if sat(K,c)]
    E={i for cl in G if any(free for _,_,free in cl) and not any(not free and (bool(y[i])^bool(neg)) for i,neg,free in cl) for i,_,_ in cl}
    expected=bool(KC) and (not sat(K,y) or any(any(c[i]!=y[i] for i in E) for c in KC))
    nf=sum(f for cl in G for _,_,f in cl)
    actual=False; prefixactual=False
    l=rng.randrange(m+1)
    for bits in product((0,1),repeat=nf):
        it=iter(bits)
        H=[[(i,next(it) if f else neg,f) for i,neg,f in cl] for cl in G]
        pos=any(sat(H,c) for c in V)
        actual|=pos and not sat(H,y)
        prefixactual|=pos and any(all(i<l for i,_,_ in cl) and not sat([cl],y) for cl in H)
    assert actual==expected
    checks+=1
    Ep={i for cl in G if all(i<l for i,_,_ in cl) and any(free for _,_,free in cl) and not any(not free and (bool(y[i])^bool(neg)) for i,neg,free in cl) for i,_,_ in cl}
    fixbad=any(all(i<l for i,_,_ in cl) and not sat([cl],y) for cl in K)
    sufficient=bool(KC) and (fixbad or any(any(c[i]!=y[i] for i in Ep) for c in KC))
    assert prefixactual==sufficient
    partial+=int(sufficient)
print('R292',checks,partial)
