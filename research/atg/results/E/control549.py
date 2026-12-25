"""Synthetic finite controls for falsified resolution trace and union-frontier DP.
Not a genuine ground-stage solver, native witness proof, or EF checker."""
from itertools import product
from random import Random
rng=Random(549)

# Full assignment-blocking clauses resolve into the empty clause; trace back
# under any assignment to its one false input. This only checks Boolean rule.
traced=0
for k in range(1,9):
    proof=[]
    ids=[]
    for bits in product((0,1),repeat=k):
        ids.append(len(proof))
        proof.append((tuple((i,1-b) for i,b in enumerate(bits)),None))
    for pivot in range(k-1,-1,-1):
        out=[]
        for a,b in zip(ids[::2],ids[1::2]):
            A,B=proof[a][0],proof[b][0]
            assert (pivot,1) in A and (pivot,0) in B
            C=tuple(x for x in A if x[0]!=pivot)
            assert C==tuple(x for x in B if x[0]!=pivot)
            out.append(len(proof));proof.append((C,(pivot,a,b)))
        ids=out
    root=ids[0];assert proof[root][0]==()
    for bits in product((0,1),repeat=k):
        u=root
        while True:
            C,info=proof[u]
            assert all(bits[i]!=b for i,b in C)
            if info is None:break
            p,a,b=info;u=b if bits[p] else a
        traced+=1

# Resource union on a random forward DAG, compare exact frontier DP to all paths.
Npaths=0; maxf=0
for _ in range(350):
    n=rng.randrange(2,13); a=rng.randrange(1,9)
    sets=[{x for x in range(a) if rng.random()<.3} for _ in range(n)]
    w=[rng.randrange(1,30) for _ in range(a)]
    edge=[[(j,rng.randrange(0,10)) for j in range(i+1,n) if rng.random()<.32] for i in range(n)]
    tail=[rng.randrange(10) for _ in range(n)]
    first={x:min(i for i,S in enumerate(sets) if x in S) for x in range(a) if any(x in S for S in sets)}
    last={x:max(i for i,S in enumerate(sets) if x in S) for x in first}
    front=[{x for x in first if first[x]<=i<=last[x]} for i in range(n)]
    maxf=max(maxf,max(map(len,front)))
    dp=[{} for i in range(n)];dp[0][frozenset()]=0
    ans=-1
    for i in range(n):
        for seen,c in dp[i].items():
            c+=sum(w[x] for x in sets[i]-seen);S=set(seen)|sets[i]
            if not edge[i]:ans=max(ans,c+tail[i])
            for j,z in edge[i]:
                state=frozenset(S&front[j]);dp[j][state]=max(dp[j].get(state,-1),c+z)
    def allcost(i,seen,c):
        c+=sum(w[x] for x in sets[i]-seen);seen=seen|sets[i]
        if not edge[i]:return [c+tail[i]]
        return [s for j,z in edge[i] for s in allcost(j,seen,c+z)]
    costs=allcost(0,set(),0);Npaths+=len(costs)
    assert ans==max(costs)
print(f"resolution_traces={traced} frontier_dags=350 enumerated_paths={Npaths} max_frontier={maxf}")
