"""Actual common-fiber W prefix, heavy-event threshold and circuit-Cook finite controls."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Fr
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q,N

def key(b):return enc([[(0,b)]])
fibers=[(0,0),(0,1),(1,0),(1,1)]
ports=[((0,),(1,)),((1,),(0,)),((0,),(1,),(0,)),((0,),)]
mask=[];packets=bits=0
for a,A in zip(fibers,ports):
    E,ep,u=compile_portfolio(A)
    b=ep[0]%2;F=key(b);w=Q.mark((b,))
    z,hit,_=run_portfolio(E,ep,u,A,F);assert hit is not None
    assert Q.qcheck(E,u,F,w,z,ep)
    # actual next source uses real chosen YES assignment in complete previous packet
    actual=Q.fields(z)[4];assert Q.val(F,actual)
    bb=1-int(Q.unmark(actual)[0]);G=key(bb);v=Q.mark((bb,))
    z2,hit2,_=run_portfolio(E,ep,u,A,G)
    ok=bool(Q.qcheck(E,u,G,v,z2,ep))
    if not ok:assert hit2 is None and Q.val(G,v)
    # Same literal E,u,A for both rounds; exact passing membership mask on real Q.
    mask.append(ok);packets+=2;bits+=len(z)+len(z2)
    print('actual common a',a,'native q',ep[0],'first raw bit',b,'second actual bit',bb,'pass mask',ok,flush=True)
assert mask==[True,True,True,False]
print('actual shared-fiber native Q',packets,'bits',bits,'retained mask mass',Fr(sum(mask),len(mask)),flush=True)

# Heavy existential event discovery: a may have arbitrarily many certificates;
# only distinct parameter values count. Finite streams simulate delayed positives.
rng=Random(2361);heavychecks=0
for n,p,k in product(range(1,11),range(1,7),range(1,4)):
    target=((1<<p)+(n+2)**k-1)//((n+2)**k)
    positives={x for x in range(1<<p) if rng.randrange(3)==0}
    events=[(rng.randrange(30),a,c) for a in positives for c in range(rng.randrange(1,6))]
    events.sort();seen=set();discovery=None
    for i,(t,a,c) in enumerate(events):
        seen.add(a)
        if discovery is None and len(seen)>=target:discovery=i
    assert (discovery is not None)==(Fr(len(positives),1<<p)>=Fr(1,(n+2)**k))
    heavychecks+=1
print('exact distinct-parameter heavy discovery controls',heavychecks,flush=True)

# Finite Boolean candidate-circuit families and actual raw joint Val evaluation.
# A descriptive toy candidate circuit uses three output bit gates:
# main bit i is a_i XOR fixed code bit s_i, plus optional constants.
# This demonstrates circuit-return versus singleton-return, not HSG.
def raw(a):return enc([[(i,b)] for i,b in enumerate(a)])
def candidate(a,s):return tuple(x^y for x,y in zip(a,s))
m=3;dom=list(product((0,1),repeat=m));tau=Fr(1,4)
counts={};vc=0
for s in dom:
    accepted=[]
    for a in dom:
        S=(a[0]==0 or a[1]==1)
        w=candidate(a,s);ok=Q.val(raw(a),Q.mark(w));vc+=1
        accepted.append(bool(S and ok))
    density=Fr(sum(accepted),len(dom))
    # true full cube as exact sample fixture, no pseudorandom generator built
    counts[s]=density
    assert (density>=3*tau/4)==(s==(0,0,0))
print('actual candidate circuit joint Val cross checks',vc,'qualified codes',sum(p>=3*tau/4 for p in counts.values()),flush=True)

# Construct exact finite Cook-style verifier for code selection. Acceptance
# predicate computed from explicit finite evaluator table, represented as OR of
# qualified code minterms. Local gate truth constraints induce genuine CNF.
# All inputs are actual code bits s, gates deterministic actual bool labels.
def gate_cnf(m,qualified):
    gates=[]
    def add(op,ins):
        j=m+len(gates);gates.append((op,tuple(ins)));return j
    def Not(i):return add('not',(i,))
    def And(i,j):return add('and',(i,j))
    def Or(i,j):return add('or',(i,j))
    def opval(op,v):
        if op=='not':return 1-v[0]
        return int(all(v)) if op=='and' else int(any(v))
    terms=[]
    for s in qualified:
        a=[i if b else Not(i) for i,b in enumerate(s)]
        t=a[0]
        for j in a[1:]:t=And(t,j)
        terms.append(t)
    if not terms:
        t=And(0,Not(0));terms=[t]
    root=terms[0]
    for t in terms[1:]:root=Or(root,t)
    C=[]
    for j,(op,ins) in enumerate(gates,m):
        for v in product((0,1),repeat=len(ins)):
            bad=1-opval(op,v)
            C.append([(i,1-x) for i,x in zip(ins,v)]+[(j,1-bad)])
    C.append([(root,1)])
    # Ensure exact witness width even if a spare terminal gate exists.
    C.append([(m+len(gates)-1,0),(m+len(gates)-1,1)])
    F=enc(C)
    def lift(s):
        w=list(s)
        for op,ins in gates:w.append(opval(op,tuple(w[i] for i in ins)))
        return tuple(w)
    return F,lift
qualified=[s for s,p in counts.items() if p>=3*tau/4]
F,lift=gate_cnf(m,qualified)
for s in dom:
    w=lift(s);assert bool(Q.val(F,Q.mark(w)))==(s in qualified)
# Cross circuit-code Γ transport on random qualified sets, exactly finite verifier.
cook=0
for _ in range(100):
    q=[s for s in dom if rng.randrange(2)]
    F,lift=gate_cnf(m,q)
    for s in dom:
        assert bool(Q.val(F,Q.mark(lift(s))))==(s in q);cook+=1
print('actual finite code-Cook witness transport checks',cook+len(dom),flush=True)
# Singleton rare-fiber branch mismatch: actual satisfiability only at a=0;
# the explicit witness is easy, but no finder can have heavy success.
for m in (4,6,8,10):
    n=2
    assert Fr(1,1<<m)<Fr(1,(n+2)) # τ = 1/4
    # Actual raw: positive unit only at all-zero a, contradictory units otherwise.
    for a in product((0,1),repeat=m):
        G=enc([[(0,1)]]) if not any(a) else enc([[(0,1)],[(0,0)]])
        ok=any(Q.val(G,Q.mark((b,))) for b in (0,1))
        assert ok==(not any(a))
print('actual rare singleton Γ toy widths',4,'all-parameter SAT checks',sum(1<<m for m in (4,6,8,10)))
