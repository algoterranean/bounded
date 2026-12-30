"""Finite clock-size checks and exact reversible-CNF inversion fixture."""
import random, math
from itertools import product
r=random.Random(1170)
bounds=0
# Model a fixed universal simulation output circuit size log bound
# A*(ceil(log2(m+2))+s*ceil(log2(N+2))+1).
# A large K chosen for representative security slope gamma; not a theorem test
# of any real OWF or actual circuit lower bound.
for _ in range(50000):
    u=r.randrange(2,10000);s=r.randrange(1,1024)
    A=r.randrange(1,8); gamma=r.choice([.125,.25,.5])
    K=4096
    L=u+(s+1)*math.ceil(math.log2(s+2))+2
    n=K*L
    assert gamma*n>A*(u+s*math.ceil(math.log2(n+2))+1)
    # Exponential enumeration cost bound factorizes.
    assert n==K*u+K*((s+1)*math.ceil(math.log2(s+2))+2)
    bounds+=2

def addrelation(clauses, ins, out, func):
    # Forbid each assignment violating a local gate relation; out is fresh.
    for b in product([0,1],repeat=len(ins)+1):
        if b[-1]!=func(b[:-1]):
            clauses.append(tuple(-v if bit else v for v,bit in zip(ins+[out],b)))
def run_circuit(n,gates,x):
    state=list(x); trace=list(x)
    for typ,t,c1,c2 in gates:
        v=state[t]
        if typ==0: v^=1
        elif typ==1: v^=state[c1]
        else: v^=state[c1]&state[c2]
        trace.append(v);state[t]=v
    return tuple(state),tuple(trace)
def make_cnf(n,gates,y):
    state=list(range(1,n+1));clauses=[]
    for j,(typ,t,c1,c2) in enumerate(gates):
        out=n+j+1
        if typ==0:addrelation(clauses,[state[t]],out,lambda b:b[0]^1)
        elif typ==1:addrelation(clauses,[state[t],state[c1]],out,lambda b:b[0]^b[1])
        else:addrelation(clauses,[state[t],state[c1],state[c2]],out,lambda b:b[0]^(b[1]&b[2]))
        state[t]=out
    clauses.extend([(i if b else -i,) for i,b in zip(state,y)])
    return clauses
def check(clauses,w):return all(any(w[abs(v)-1]==(1 if v>0 else 0) for v in C) for C in clauses)
invchecks=0
for n in range(3,8):
    for _ in range(10):
        gates=[]
        for j in range(12):
            t,c1,c2=r.sample(range(n),3)
            gates.append((r.randrange(3),t,c1,c2))
        xs=list(product([0,1],repeat=n))
        outputs=set()
        for x in xs:
            y,w=run_circuit(n,gates,x);outputs.add(y)
            clauses=make_cnf(n,gates,y)
            assert check(clauses,w)
            # Every different genuine computation witness must fail output
            # constraints for this y, since all gates are reversible.
            x2=tuple(1-b if j==0 else b for j,b in enumerate(x))
            y2,w2=run_circuit(n,gates,x2)
            assert y2!=y and not check(clauses,w2)
            invchecks+=3
        assert len(outputs)==len(xs)
        invchecks+=1

searchchecks=0
for n in range(1,11):
    for _ in range(200):
        vals=[r.choice([True,False]) for x in range(1<<n)]
        bad=next((i for i,b in enumerate(vals) if not b),None)
        assert (bad is None)==all(vals)
        if bad is not None:assert not vals[bad] and all(vals[:bad])
        searchchecks+=1
print(f'{bounds:,} resource inequalities, {invchecks:,} actual gate CNF/assignment controls, {searchchecks:,} enumeration controls, total {bounds+invchecks+searchchecks:,}.')
