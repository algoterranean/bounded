"""Finite sanity checks of G359: affine-gadget acquisition and Boolean coefficient row spans."""
import random, itertools

rng=random.Random(359)

def extend(basis, v):
    while v:
        j=v.bit_length()-1
        if j not in basis:
            basis[j]=v
            return True
        v^=basis[j]
    return False

def affine(row, t):
    mask,const=row
    return ((mask&t).bit_count()^const)&1

def coeff(fun,k):
    a=[fun(t) for t in range(1<<k)]
    for j in range(k):
        for u in range(1<<k):
            if u&(1<<j): a[u]^=a[u^(1<<j)]
    return sum(x<<u for u,x in enumerate(a))

def eval_coeff(v,t):
    return sum(((v>>u)&1) for u in range(v.bit_length()) if (u&t)==u)&1

def row_indicator(rows,k):
    # Product of affine functions evaluated in squarefree Boolean ring.
    poly={0}
    for mask,const in rows:
        factor=({0} if const else set())|{1<<j for j in range(k) if mask&(1<<j)}
        out=set()
        for u in poly:
            for v in factor: out.symmetric_difference_update({u|v})
        poly=out
    return sum(1<<u for u in poly)

def false_rows(clause,chart):
    return [(chart[abs(i)-1][0],chart[abs(i)-1][1] ^ (i>0)) for i in clause]

def clause_truth(clause,x):
    return any(bool((x>>(abs(i)-1))&1)==(i>0) for i in clause)

gchecks=0
for _ in range(200):
    k=rng.randrange(1,5); M=k+rng.randrange(1,4)
    chart=[(1<<j,0) for j in range(k)] + [(rng.randrange(1<<k),rng.randrange(2)) for j in range(M-k)]
    # Create actual local forbidden-assignment clauses.
    gadgets=[]
    for i,(mask,c) in enumerate(chart[k:],k+1):
        supp=[j+1 for j in range(k) if mask>>j&1]
        for bits in itertools.product((0,1),repeat=len(supp)):
            incorrect=1^(sum(bits)%2)^c
            forbidden=list(zip(supp,bits))+[(i,incorrect)]
            gadgets.append([j if b==0 else -j for j,b in forbidden])
    chartpts={sum(affine(row,t)<<j for j,row in enumerate(chart)) for t in range(1<<k)}
    assert chartpts=={x for x in range(1<<M) if all(clause_truth(c,x) for c in gadgets)}
    gchecks+=1
    clauses=[[rng.choice((-1,1))*rng.randrange(1,M+1) for z in range(rng.randrange(0,8))]
             for j in range(rng.randrange(0,10))]
    prefix=[rng.randrange(2) for j in range(rng.randrange(M+1))]
    basis={}
    for c in clauses:
        rows=false_rows(c,chart)
        v=row_indicator(rows,k)
        assert v==coeff(lambda t: int(all(affine(row,t) for row in rows)),k)
        sats=[t for t in range(1<<k) if all(affine(row,t) for row in rows)]
        if sats:
            assert len(sats)&(len(sats)-1)==0
            rank=k-(len(sats).bit_length()-1)
            assert all(u.bit_count()<=rank for u in range(v.bit_length()) if v>>u&1)
        else: assert v==0
        extend(basis,v)
    compat_basis=basis.copy()
    for j,b in enumerate(prefix):
        mask,const=chart[j]
        extend(compat_basis,row_indicator([(mask,const^b)],k))
    bare={t for t in range(1<<k) if not any(eval_coeff(v,t) for v in basis.values())}
    compat={t for t in range(1<<k) if not any(eval_coeff(v,t) for v in compat_basis.values())}
    actual={x for x in range(1<<M) if all(clause_truth(c,x) for c in gadgets+clauses)}
    lifted=lambda T: {sum(affine(row,t)<<j for j,row in enumerate(chart)) for t in T}
    assert lifted(bare)==actual
    assert lifted(compat)=={x for x in actual if all((x>>j)&1==b for j,b in enumerate(prefix))}
print(f"passed {gchecks} exhaustive gadget, polynomial tensor, common-zero and prefix-compatibility controls")
