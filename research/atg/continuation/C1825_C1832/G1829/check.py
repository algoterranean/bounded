from random import Random
from fractions import Fraction
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1829raw",p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=Random(1829)

def children(lo,hi,Q):
    q=[lo-1]+sorted(i for i in set(Q) if lo<=i<=hi)+[hi+1]
    return [(a+1,b-1) for a,b in zip(q,q[1:]) if a+1<=b-1]

@lru_cache(None)
def opt(n,ts):
    if n==0 or not ts:return 0
    return max(k+sum(opt(b-a+1,ts[1:]) for a,b in children(1,n,Q))
               for k in range(min(n,ts[0])+1) for Q in combinations(range(1,n+1),k))
checks=0
for n in range(1,13):
    for ts in product(range(4),repeat=3):
        assert opt(n,ts)==min(n,__import__('math').prod(t+1 for t in ts)-1)
        checks+=1

# Random subset lists include arbitrary out-of-interval positions.
mixtures=transitions=0
for _ in range(300):
    M=rng.randint(4,20);ts=[rng.randint(0,5) for i in range(4)]
    A={(1,M):Fraction(1)};cap=1;S=0
    for t in ts:
        B={};win=0
        for (lo,hi),mass in A.items():
            Qs=[]
            for i in range(7):
                live=rng.sample(range(lo,hi+1),rng.randint(0,min(t,hi-lo+1)))
                others=[i for i in range(1,M+1) if i<lo or i>hi]
                Qs.append(set(live+rng.sample(others,rng.randint(0,len(others)))))
            for Q in Qs:
                pp=mass/len(Qs);k=sum(lo<=i<=hi for i in Q);win+=k*pp
                child=children(lo,hi,Q)
                assert len(child)<=k+1
                for a,b in child:
                    B[a,b]=B.get((a,b),0)+pp
                    for j,jj in product(range(a,b+1),repeat=2):
                        for i in Q:
                            assert (i<j)==(i<jj) and (i>j)==(i>jj)
                            reveal=i+1 if i<j else i
                            assert (reveal<=j)==(reveal<=jj)
                            transitions+=1
        assert win<=t*cap
        S+=win;cap*=t+1
        assert sum(B.values())<=cap and S<=cap-1
        A=B
    assert S<=M
    mixtures+=1

# Actual marked raw Boolean toy relation: each H_i one unit on its own
# binary witness, except hidden boundary contradictory. F includes every
# guarded H_i clause, every monotone gate definition, selected output.
def gate_clauses(o,a,b,op):
    if op=='and':return [((o,0),(a,1)),((o,0),(b,1)),((o,1),(a,0),(b,0))]
    return [((o,1),(a,0)),((o,1),(b,0)),((o,0),(a,1),(b,1))]
def plan(M,gates,lo,hi):
    cost=[int(lo<=i<=hi) for i in range(M)];choose=[]
    for op,a,b in gates:
        if op=='and':cost.append(cost[a]+cost[b]);choose.append((a,b))
        else:
            i=min((a,b),key=lambda j:(cost[j],j));cost.append(cost[i]);choose.append((i,))
    target=M+len(gates)-1;marked={target}
    for i in range(target,M-1,-1):
        if i in marked:marked.update(choose[i-M])
    return {i for i in marked if i<M},cost[-1]
raw=success=hit=wide=0
for trial in range(500):
    M=rng.randint(4,14);lo=rng.randrange(M);hi=rng.randrange(lo,M);j=rng.randrange(lo,hi+1)
    gates=[]
    for i in range(rng.randint(3,14)):
        a,b=[rng.randrange(M+i) for k in range(2)]
        gates.append((rng.choice(('and','or')),a,b))
    # Force use of many inactive edges in some cases, not artificial
    # count: their guarded clauses will actually need their witnesses.
    out=M+len(gates)-1
    if trial%2==0:
        for i in range(M):
            if i<lo or i>hi:
                gates.append(('and',out,i));out+=1
    S,c=plan(M,gates,lo,hi);live=sum(lo<=i<=hi for i in S)
    assert live<=c
    wide+=int(len(S)>live)
    bits=[rng.randrange(2) for i in range(M)]
    H=[P.encode((((0,1),),((0,0),)) if i==j else (((0,bits[i]),),)) for i in range(M)]
    # values: first M gates are masks; next gates C; following M are H witnesses.
    off=M+len(gates);clauses=[]
    for i,h in enumerate(H):
        for clause in P.parse(h):
            clauses.append(((i,0),)+tuple((off+i+v,b) for v,b in clause))
    for l,(op,a,b) in enumerate(gates):clauses.extend(gate_clauses(M+l,a,b,op))
    clauses.append(((out,1),))
    F=P.encode(tuple(clauses))
    if j in S:hit+=1;continue
    mask=[int(i in S) for i in range(M)]
    for op,a,b in gates:mask.append((mask[a]&mask[b]) if op=='and' else (mask[a]|mask[b]))
    assert mask[out]
    for i in S:assert P.verify(H[i],P.mark((bits[i],)))
    assert P.verify(F,P.mark(tuple(mask+bits)))
    raw+=len(F);success+=1
print(f'{checks} exact optimal capacities; {mixtures} random batch mass trees, {transitions} consistent-side coordinate controls')
print(f'500 actual toy raw marked monotone fixtures: {success} genuine lifts, {hit} boundary hits, {wide} outside-interval support cases, {raw} lifted raw bits')
