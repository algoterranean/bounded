from itertools import product
from random import Random
# Exact toy finite teacher strategy: valid winning disjunction excludes existence
# of all-failed path; oracle checking all actual witnesses stops at hard candidate.
rng=Random(1787); checks=0
for depth in range(1,7):
    for _ in range(1000):
        # binary tree where each internal node can have valid teacher replies,
        # every depth-(depth-1) node has no replies (forced winning learner).
        tree={}
        for d in range(depth):
            for hist in product(range(2),repeat=d):
                tree[hist]=[] if d==depth-1 else [a for a in range(2) if rng.randrange(2)]
        hist=()
        while tree[hist]:
            hist += (tree[hist][0],)
        assert len(hist)<depth and not tree[hist]
        checks+=1
# Affine parity hash bit-by-bit query reconstruction for each unique bucket,
# rejecting any reconstructed candidate not genuinely in bucket.
for w in range(1,5):
    U=tuple(range(1<<w))
    for _ in range(1000):
        W={x for x in U if rng.randrange(2)}
        rows=[rng.randrange(1<<w) for _ in range(rng.randrange(1,w+1))]
        rhs=[rng.randrange(2) for _ in rows]
        S={x for x in W if all(((x&r).bit_count()%2)==b for r,b in zip(rows,rhs))}
        if S:
            reconstructed=sum((1<<i) for i in range(w) if any(x&(1<<i) for x in S))
            if len(S)==1: assert reconstructed==next(iter(S))
            if reconstructed not in S: assert len(S)>1
        checks+=1
# Padding/exponential hard threshold arithmetic: c selected after D and delta.
for D,delta_num,delta_den,n in product(range(1,9),range(1,4),range(2,6),range(2,50)):
    c=(D*delta_den)//delta_num+2
    logceil=(n+1).bit_length()
    m=c*logceil
    exponent=(delta_num*m)//delta_den
    assert 1<<exponent >= (n+2)**D
    checks+=1
print('passed',checks,'finite teacher, affine-hash reconstruction, and exponential padding bounds')
