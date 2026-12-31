"""Actual finite raw SAT maximum-witness and adaptive-transcript controls.
No EXP oracle implementation, no actual proof extraction.
"""
import itertools,sys,importlib.util,random
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('pq3422',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q);N=Q.N
rng=random.Random(3422)
vals=bits=queries=0
def allowed_cnf(n,mask):
    U=list(itertools.product(range(2),repeat=n))
    return [[(i,not bool(w[i])) for i in range(n)] for j,w in enumerate(U) if not (mask>>j)&1]
def raw_model(n,C):
    global vals,bits,queries
    F=N.encode_formula(C+[[(i,True),(i,False)] for i in range(n)])
    U=list(itertools.product(range(2),repeat=n));queries+=1;bits+=len(F)
    out=[w for w in U if N.raw_verify(F,w)];vals+=len(U)
    return out

boundaries=0
for n in range(1,4):
    m=1<<n
    for mask in range(1<<m):
        C=allowed_cnf(n,mask)
        def theta(x):
            if x==0:return True
            # actual raw SAT query asserting an accepted word of value ≥x−1
            ge=((1<<m)-1)^((1<<min(x-1,m))-1)
            return bool(raw_model(n,C+allowed_cnf(n,ge)))
        lo,hi=0,m+1
        assert not theta(hi)
        while hi-lo>1:
            mid=(lo+hi)//2
            if theta(mid):lo=mid
            else:hi=mid
        assert theta(lo) and not theta(lo+1)
        assert lo==mask.bit_length()
        boundaries+=1
print('raw lex-boundary cases',boundaries,'queries',queries,'actual Val',vals,'raw bits',bits)

# Adaptive transcript reduction. Every positive answer has its *own*
# genuine checkable witness; each negative answer has none required.
# A transcript variable precedes all witness variables in lex order.
q0,v0,b0=queries,vals,bits
cases=responses=0
for r in (1,2,3):
    for trial in range(24):
        source={p:rng.randrange(4) for d in range(r) for p in itertools.product(range(2),repeat=d)}
        C=[]
        for prefix,local in source.items():
            i=len(prefix)
            guard=[(j,not bool(b)) for j,b in enumerate(prefix)] + [(i,False)]
            for cl in allowed_cnf(1,local):
                C.append(guard+[(r+i,b) for _,b in cl])
        full=raw_model(2*r,C);assert full
        winner=max(full)[:r]
        actual=()
        for i in range(r):
            local=source[actual]
            truth=bool(raw_model(1,allowed_cnf(1,local)))
            actual+=(int(truth),)
        assert winner==actual
        cases+=1;responses+=r
print('adaptive actual source cases',cases,'oracle responses',responses,'raw queries',queries-q0,'actual Val',vals-v0,'raw bits',bits-b0)
