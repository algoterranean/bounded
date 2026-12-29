"""Exact bounded-support Boolean projection on actual marked raw CNF.
Uses checked FD tables of Z1939 and brute tiny oracle, not the external #k algorithm."""
from pathlib import Path
from itertools import product
import random
HERE=Path(__file__).resolve().parent
p=HERE.parents[1]/'C1937_C1944/Z1939/check.py'
ns={'__file__':str(p),'__name__':'fiber_support'}
exec(p.read_text().split('for _ in range(100):')[0],ns)
a=ns['a']; deps=ns['deps']; clause=ns['clause']
rng=random.Random(1946)

def projection(F, cap):
    C=a.parse(F); vs=sorted({i for c in C for i,b in c})
    fd=deps(F,vs)
    if fd is None: return None
    functions={}; frontier=[]
    for j in range(len(vs)):
        chosen=None
        for pred,y,table in fd:
            if y!=j or not all(i in functions for i in pred):continue
            support=tuple(sorted(set().union(*(set(functions[i][0]) for i in pred))))
            if len(support)>cap:continue
            chosen=(pred,table,support);break
        if chosen is None:
            frontier.append(j);functions[j]=((j,),{(0,):0,(1,):1})
        else:
            pred,table,support=chosen;values={}
            for bits in product((0,1),repeat=len(support)):
                z=dict(zip(support,bits))
                x=tuple(functions[i][1][tuple(z[k] for k in functions[i][0])] for i in pred)
                values[bits]=table.get(x,0)
            functions[j]=(support,values)
    return vs,frontier,functions

def compile_constraint(C, idx, functions):
    S=tuple(sorted(set().union(*(set(functions[idx[v]][0]) for v,b in C))))
    clauses=[]
    for bits in product((0,1),repeat=len(S)):
        z=dict(zip(S,bits))
        if not any(functions[idx[v]][1][tuple(z[i] for i in functions[idx[v]][0])]==b for v,b in C):
            clauses.append(tuple((v,1-b) for v,b in zip(S,bits)))
    return clauses

def lift(F,projection,z):
    vs,frontier,functions=projection
    w=[0]*a.width(a.parse(F))
    for j,v in enumerate(vs):
        support,table=functions[j];w[v]=table[tuple(z[i] for i in support)]
    return a.mark(w)
def solve(F,t,k):
    C=a.parse(F);P=projection(F,t)
    if P is None:return set(),0,0
    vs,B,fn=P;idx={v:i for i,v in enumerate(vs)}
    long=[c for c in C if len(c)>k]
    short=[c for c in C if len(c)<=k]
    base=[p for c in short for p in compile_constraint(c,idx,fn)]
    assert all(len(c)<=t*k for c in base)
    outputs=set();branches=0
    for choice in product(*long):
        compiled=base+[p for lit in choice for p in compile_constraint((lit,),idx,fn)]
        assert all(len(c)<=t*k for c in compiled)
        branches+=1
        for bits in product((0,1),repeat=len(B)):
            z=dict(zip(B,bits))
            if all(any(z[i]==b for i,b in c) for c in compiled):
                w=lift(F,P,z);assert a.verify(F,w);outputs.add(w)
    return outputs,len(B),branches

random_cases=checks=branches=gate_cases=compressed=rawbits=0
for _ in range(180):
    n=rng.randrange(1,7)
    C=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,6))) for _ in range(rng.randrange(1,6))]
    C.extend(((i,0),(i,1)) for i in range(n))
    F=a.encode(C);expected={a.mark(w) for w in product((0,1),repeat=n) if a.verify(F,a.mark(w))}
    got,g,b=solve(F,2,3)
    assert got==expected;random_cases+=1;checks+=len(got);branches+=b;rawbits+=len(F)
# Connected trace, all gates OR on shared exogenous inputs or reuse same 2-bit support.
# Finite expected lift via independently generated gate values, not brute huge full trace.
for g,N in [(4,12),(5,25),(6,49),(6,96),(7,136)]:
    C=[];G=[]
    for j in range(g,N):
        p=1+(j-g)%(g-1)
        # every gate has same shared x0 and x_p or prior gate on same pair
        pred=p if j<2*g-1 else j-(g-1)
        kind='or' if j%2 else 'and'
        f=(lambda x,y:x|y) if kind=='or' else (lambda x,y:x&y)
        C.extend(clause((0,pred,j),lambda z,f=f:z[2]==f(z[0],z[1])))
        G.append((pred,f))
    C.extend(((i,0),(i,1)) for i in range(N));C.append(((N-1,1),))
    rng.shuffle(C);F=a.encode(C);expected=set()
    for inp in product((0,1),repeat=g):
        w=list(inp)
        for pred,f in G:w.append(f(w[0],w[pred]))
        W=a.mark(w)
        if w[-1]:
            assert a.verify(F,W);expected.add(W)
    got,q,b=solve(F,2,3);assert got==expected and q<=g
    gate_cases+=1;compressed+=N-q;checks+=len(got);branches+=b;rawbits+=len(F)
print(f'raw={random_cases}; connected traces={gate_cases}; rawbits={rawbits}; verified distinct full witnesses={checks}; branch checks={branches}; eliminated trace coordinates={compressed}')
