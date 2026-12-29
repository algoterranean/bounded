import random,itertools,hashlib
rng=random.Random(1945)
# Genuine finite PLS fixture: each input is an explicit permutation path, all states feasible,
# deterministic neighbor moves one step toward unique local optimum and strict cost decrease.
N=64
instances=[]
for j in range(64):
    path=list(range(N));rng.shuffle(path);pos={x:i for i,x in enumerate(path)}
    nxt={x:path[min(i+1,N-1)] for i,x in enumerate(path)};cost={x:N-i for x,i in pos.items()}
    assert all(nxt[x]==x or cost[nxt[x]]<cost[x] for x in path)
    instances.append((path,pos,nxt,cost))
def valid(inst,w):return inst[2][w]==w
# Simulated finite roster of source algorithms, each tries a different bounded number
# of local steps from a random seed; union solver returns any actually verified local optimum.
counts=[];tests=good=0
for inst in instances:
    hits=0
    for trial in range(128):
        solved=False
        for length in (0,1,3,7):
            w=rng.randrange(N)
            for _ in range(length):w=inst[2][w]
            tests+=1
            h=valid(inst,w);good+=h;solved|=h
        hits+=solved
    counts.append(hits)
assert any(3*h<=2*128 for h in counts)
failures=sum(128-h for h in counts)
# Toy compressed function (not cryptographically collision resistant). Actual collision
# predicate and projection from represented candidate tuple use exact function output.
collisions=pairchecks=0
for seed in range(32):
    def f(x):return hashlib.sha256(bytes([seed,x])).digest()[0]%8
    pairs=[(x,y) for x in range(16) for y in range(x+1,16)]
    cs=[(x,y) for x,y in pairs if f(x)==f(y)];assert cs
    for x,y in pairs:
        pairchecks+=1
        if f(x)==f(y):
            assert x!=y and x<16 and y<16 and f(x)<8 and f(y)<8
            collisions+=1
print(f'{len(instances)} finite PLS path instances, {tests} actual checked candidate outputs, {good} local optima, {failures} joint-failure trials')
print(f'{32} toy 2-to-1 domain compression keys, {pairchecks} exact pair checks, {collisions} actual projected collisions')
print('These toy tasks are easy with explicit tables; no PLS or collision-resistance hardness is inferred from controls.')
