from itertools import product
from random import Random
rng=Random(1779)
def sat(clauses, w): return all(any(w[abs(l)] == (l>0) for l in C) for C in clauses)
def rows(V): return [dict(zip(V,a)) for a in product([False,True],repeat=len(V))]
def key(V,w): return tuple(w[v] for v in V)
def trial(bs, pars, cs):
    n=len(bs)
    I=[sorted(set().union(*(set(bs[i])&set(bs[j]) for j in range(n) if pars[j]==i or pars[i]==j))) for i in range(n)]
    P=[sorted(set(bs[i])&set(bs[pars[i]])) if i else [] for i in range(n)]
    loc=[]; witness=[]
    for i in range(n):
        t={}; wtab={}
        for a in rows(I[i]):
            k=key(I[i],a)
            opts=[w for w in rows(bs[i]) if key(I[i],w)==k and sat(cs[i],w)]
            t[k]=not opts
            if opts:wtab[k]=opts[0]
        loc.append(t);witness.append(wtab)
    dp=[{} for _ in bs]
    nxt=[{} for _ in bs]
    for i in reversed(range(n)):
        for u in rows(P[i]):
            ku=key(P[i],u)
            opts=[a for a in rows(I[i]) if key(P[i],a)==ku and not loc[i][key(I[i],a)] and all(not dp[j][key(P[j],a)] for j in range(i+1,n) if pars[j]==i)]
            dp[i][ku]=not opts
            if opts:nxt[i][ku]=opts[0]
    variables=sorted(set().union(*map(set,bs)))
    genuine=[w for w in rows(variables) if all(sat(C,w) for C in cs)]
    assert dp[0][()]==(not genuine)
    if not dp[0][()]:
        assembled={}
        def build(i,u):
            a=nxt[i][key(P[i],u)]
            for v,z in witness[i][key(I[i],a)].items():
                assert v not in assembled or assembled[v]==z
                assembled[v]=z
            for j in range(i+1,n):
                if pars[j]==i:build(j,a)
        build(0,{})
        assert all(sat(C,assembled) for C in cs)
    # Remove arbitrary negative rows: no false positive can be produced.
    for i in range(n):
        for k in loc[i]:loc[i][k]&=bool(rng.randrange(2))
    for i in reversed(range(n)):
        for u in rows(P[i]):
            dp[i][key(P[i],u)]=all(loc[i][key(I[i],a)] or any(dp[j][key(P[j],a)] for j in range(i+1,n) if pars[j]==i) for a in rows(I[i]) if key(P[i],a)==key(P[i],u))
    assert not genuine or not dp[0][()]
    return bool(genuine)
# All unconstrained bags satisfiable but joint contradiction across interface.
assert not trial([[1],[1]],[None,0],[[[1]],[[-1]]])
count=0
for _ in range(2500):
    b=rng.randint(2,5)
    pars=[None]+[rng.randrange(i) for i in range(1,b)]
    bs=[[1,2]]
    for i in range(1,b):
        s=[v for v in bs[pars[i]] if rng.randrange(2)]+[i+2]
        bs.append(s)
    cs=[]
    for V in bs:
        cs.append([[v*(1 if rng.randrange(2) else -1) for v in rng.sample(V,rng.randint(1,len(V)))] for _ in range(rng.randrange(5))])
    count+=trial(bs,pars,cs)
print(f'2500 actual clause-tree instances; {count} SAT / {2500-count} UNSAT; exact assembly, sound partial-table controls, plus shared-variable contradiction')
