from itertools import product
import random
rng=random.Random(1873)

def check(f,w):
    return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)

def assignments(n): return product((0,1),repeat=n)

def solve(f,n): return next((w for w in assignments(n) if check(f,w)),None)

# Actual raw CNF for F(x) and x lexicographically less than w; named prefix bits first.
def smaller(f,w):
    n=len(w); sel=list(range(n+1,2*n+1)); g=list(f); g.append(tuple(sel))
    for i,s in enumerate(sel):
        if w[i]==0: g.append((-s,)); continue
        g.append((-s,-(i+1)))
        for j in range(i): g.append((-s,(j+1) if w[j] else -(j+1)))
    return tuple(g),2*n

def restrict(f,p): return tuple(f)+tuple(((j+1) if b else -(j+1),) for j,b in enumerate(p))

raw=minimum=negative=projection=greedy=0
for n in range(1,6):
    for _ in range(100):
        f=tuple(tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(1,4))) for _ in range(rng.randint(1,9)))
        model=[w for w in assignments(n) if check(f,w)]
        for w in assignments(n):
            g,m=smaller(f,w)
            # Verify actual every satisfying assignment projects to lex-smaller original witness.
            projected={z[:n] for z in assignments(m) if check(g,z)}
            expect={z for z in model if z<w}
            assert projected==expect
            raw+=1; projection+=len(projected)
        if not model: negative+=1; continue
        w=model[0]; g,m=smaller(f,w)
        assert solve(g,m) is None # concrete certified minimum using toy exhaustive checker
        minimum+=1
        prefix=()
        for j in range(n):
            zero=restrict(f,prefix+(0,))
            prefix+=(0 if solve(zero,n) is not None else 1,)
            assert solve(restrict(f,prefix),n) is not None
            greedy+=1
        assert prefix==w
        # Arbitrary projected coordinate block: prefix lexical ordering gives minimal projected y.
        for k in range(n+1): assert w[:k]==min(z[:k] for z in model)
print(f'500 genuine small raw CNFs, {raw} strict-comparator encodings, {projection} checked projected smaller assignments')
print(f'{minimum} checked minimum records, {negative} genuinely negative inputs, {greedy} actual checked greedy prefix steps')
print('Finite toy checking exhaustively enumerates at most 10 Boolean variables; not a general feasible certificate of UNSAT or proposed actual model construction.')
