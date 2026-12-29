"""Exhaustive small-instance controls for target planting and true CNF witnesses."""
from itertools import permutations, product


def swap(a,b,x):
    return b if x==a else a if x==b else x


def plant(p, xs, ys):
    out=list(p)
    sigma=list(range(len(p)))
    for x,y in zip(xs,ys):
        a=out[x]
        out=[swap(a,y,z) for z in out]
        sigma=[swap(a,y,z) for z in sigma]
    return out,sigma


def raw_preimage_cnf(p,y):
    """Actual propositional CNF in input bits only; exclude every nonpreimage.
    This truth-table compiler is exponential and used strictly as toy control;
    the asymptotic proof uses uniform circuits/Cook-Levin, not this compiler.
    """
    bits=(len(p)-1).bit_length()
    return [[-(j+1) if (x>>j)&1 else j+1 for j in range(bits)]
            for x in range(len(p)) if p[x]!=y]


def accepts(cnf,x):
    return all(any(bool((x>>(abs(a)-1))&1)==(a>0) for a in clause)
               for clause in cnf)

cases=events=cnfs=0
for n in (2,4):
    for p0 in permutations(range(n)):
        for k in range(n+1):
            for xs in permutations(range(n),k):
                for ys in permutations(range(n),k):
                    p,sigma=plant(p0,xs,ys)
                    assert sorted(p)==list(range(n)) and sorted(sigma)==list(range(n))
                    assert all(p[x]==y for x,y in zip(xs,ys))
                    assert all(p[x]==sigma[p0[x]] for x in range(n))
                    for x,y in zip(xs,ys):
                        cf=raw_preimage_cnf(p,y)
                        assert [z for z in range(n) if accepts(cf,z)]==[x]
                        cnfs+=1
                    # Pointwise invariance for every possible inverter output, on each challenge.
                    for x,z in product(range(n), repeat=2):
                        assert ((p[z]==p[x])==(p0[z]==p0[x]))
                        events+=1
                    cases+=1
print(f'planting cases={cases}; per-input success equivalences={events}; CNF witness cases={cnfs}')
