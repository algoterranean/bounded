from itertools import product
from collections import defaultdict
from math import prod

def source(core, summaries, protected=None):
    # Toy finite menu simulation: code/history metadata uses every summary,
    # while full requests depend dynamically on earlier revealed values.
    state = sum((i+1)*a for i,a in enumerate(summaries)) % 17
    reveals = {}
    for k in range(4):
        j = (state+k) % len(core)
        if (state+summaries[j]) % 3 == 0:
            if j == protected:
                return None
            reveals[j] = core[j]
            state = (state*7+core[j]) % 17
        else:
            state = (state*5+summaries[j]) % 17
    return tuple(summaries), tuple(sorted(reveals.items())), state

def menu(core, j):
    summaries = [a%2 for a in core]
    for s in range(2):
        guessed = summaries.copy()
        guessed[j] = s
        b = source(core, guessed, j)
        if b is not None:
            yield b

nmenu = 0
for core in product(range(6), repeat=3):
    genuine = source(core,[a%2 for a in core])
    for j in range(3):
        possibilities = tuple(menu(core,j))
        if j not in dict(genuine[1]):
            assert genuine in possibilities
        else:
            # Every candidate simulation omits the actual unavailable witness.
            assert all(j not in dict(b[1]) for b in possibilities)
        assert len(possibilities)<=2
        nmenu += 1

def val(p,n):
    if n==0: return float('inf')
    k=0
    while n%p==0:
        n//=p;k+=1
    return k

def syn2(r): return ((r[0]+r[1])%2,)
def syn3(r): return ((r[0]+r[1])%3,r[2]%3)
def theta(p,a): return p-1 if a==0 else -1
def dotobs(s,weight):
    # Some nested deterministic factual observables of public summary only.
    first=source((2,5,1),(s[0],s[1]%2,s[2]%2),0)
    code=(s[0]+5*s[1]+7*s[2])%17
    record=(code,code*code%17,weight)
    return first, code, record

bins=defaultdict(list)
for a in product(range(2),repeat=4):
    for b in product(range(3),repeat=4):
        s=syn2(a)+syn3(b)
        bins[s].append((a,b))
M=2**4*3**4
L=2*3**2
K=M//L
assert len(bins)==L and sum(map(len,bins.values()))==M
nobs=nsigned=nrank=0
for s,rs in bins.items():
    assert len(rs)==K
    assert len({dotobs(s,17) for a,b in rs})==1
    nobs+=len(rs)
    # ell2=a[2], ell3=b[3]; each is free on its respective fibre.
    assert [sum(a[2]==x for a,b in rs) for x in range(2)]==[K//2]*2
    assert [sum(b[3]==x for a,b in rs) for x in range(3)]==[K//3]*3
    V=(1+s[0],2+s[1],3+s[2])
    U=(2,-4,5)
    W=(-3,1,7)
    for f in [1, s[0], s[1], s[2], s[0]*s[1], s[1]*s[2], (s[0]+s[1]+s[2])**3]:
        agg=tuple(sum(f*(v+theta(2,a[2])*u+theta(3,b[3])*w) for a,b in rs)
                  for v,u,w in zip(V,U,W))
        assert agg==tuple(K*f*v for v in V)
        assert all(val(2,x)>=3 and val(3,x)>=2 for x in agg)
        nsigned+=1
    # Diagonal tensor pure-fibre indicator support rank counts.
    for N in range(1,5):
        assert K**N*L**N==M**N
        assert K**N<M**N
        # Nonzero diagonal entries of indicator equal 1 at each prime.
        assert val(2,K**N)==3*N and val(3,K**N)==2*N
        nrank+=1
print(f"PASS: {nmenu} target-menu controls; {nobs} actual padding-observer controls; {nsigned} signed-product aggregate controls; {nrank} rank/valuation tensor controls")
