from itertools import product, combinations
from random import Random
R = Random(1153)

def reduce(v, pivots):
    while v:
        p=v.bit_length()-1
        if p not in pivots: return v
        v ^= pivots[p]
    return 0

def basis(actual):
    pivots, out = {}, []
    for v, path in actual:
        r=reduce(v,pivots)
        if r:
            pivots[r.bit_length()-1]=r
            out.append((v,path))
    return out, pivots

def mat(v, rows):
    out=0
    for i,r in enumerate(rows):
        if (v>>i)&1: out ^= r
    return out

def evaluate(start, layers, path):
    v=start
    for pair,b in zip(layers,path): v=mat(v,pair[b])
    return v

checked_path=checked_pivot=checked_rank=0
for _ in range(240):
    L=R.randrange(1,10)
    widths=[R.randrange(1,8) for _ in range(L+1)]
    start=R.randrange(1<<widths[0])
    layers=[[[R.randrange(1<<widths[i+1]) for _ in range(widths[i])] for b in range(2)] for i in range(L)]
    B=[(start,())] if start else []
    for pair in layers:
        B,pivots=basis((mat(v,pair[b]),p+(b,)) for v,p in B for b in range(2))
    all_rows=[]
    for path in product(range(2),repeat=L):
        v=evaluate(start,layers,path)
        assert reduce(v,pivots)==0
        all_rows.append((v,path))
        checked_path+=1
    assert len(B)==len(basis(all_rows)[0]); checked_rank+=1
    for v,p in B:
        assert evaluate(start,layers,p)==v
        checked_pivot+=1

def monos(r,d):
    return [sum(1<<i for i in t) for k in range(min(d,r)+1) for t in combinations(range(r),k)]

def peval(poly, theta):
    return sum(1 for s in poly if (theta&s)==s)%2

def submasks(s):
    t=s
    while True:
        yield t
        if not t: return
        t=(t-1)&s

checked_clause=0
for _ in range(150):
    r=R.randrange(2,9)
    d=R.randrange(1,3)
    P=[set(t for t in monos(r,d) if R.randrange(2)) for j in range(3)]
    signs=[R.randrange(2) for j in range(3)]
    def failure(theta):
        return int(not any(peval(p,theta)^s for p,s in zip(P,signs)))
    coefs={s for s in monos(r,3*d) if sum(failure(t) for t in submasks(s))%2}
    for theta in range(1<<r):
        assert peval(coefs,theta)==failure(theta)
        checked_clause+=1

checked_menu=0
for r in range(20):
    for delta in range(6):
        cap=r+delta
        menu=list(range(max(0,cap-5),cap+1))
        assert max(v for v in menu if v<=r)==r
        checked_menu+=1

print(f"TT actual-row span checks: {checked_path}; actual pivots: {checked_pivot}; rank equalities: {checked_rank}")
print(f"exact lifted three-clause evaluations: {checked_clause}; finite-rank menu controls: {checked_menu}")
# Point-error family: legal 3-CNF F_x, shared satisfying all-ones witness.
# First clause forces v0; two different tautological padding clauses encode each bit.
point_entries=0
for k in range(1,9):
    def formula(x):
        return ((1,1,1),)+tuple((i+2,-(i+2),1 if (x>>i)&1 else -1) for i in range(k))
    F=[formula(x) for x in range(1<<k)]
    assert len(set(F))==len(F)
    rows=[]
    for x in range(1<<k):
        row=0
        for theta in range(1<<k):
            # All-one output except on its own encoded formula.
            first_var = F[x]!=F[theta]
            if not first_var: row |= 1<<theta
            assert (not first_var)==(x==theta)
            point_entries+=1
        rows.append((row,(x,)))
    assert len(basis(rows)[0])==1<<k
print(f"point-error identity entries: {point_entries}; ranks 2^k for k=1,...,8")
