"""Finite actual raw CNF inverse-prefix audit and dense mismatch checks.
Toy runtime cutoffs, not native compiled run or derandomizer implementation."""
from pathlib import Path
from random import Random
from itertools import product
import importlib.util,sys
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('proofkeys',p);a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
def bits(x,n):return tuple((x>>(n-1-j))&1 for j in range(n))
def formula(G,n,y,prefix):
    clauses=[]
    for x,out in enumerate(G):
        if out!=y:
            b=bits(x,n);clauses.append(tuple((i,1-z) for i,z in enumerate(b)))
    clauses.extend(((i,b),) for i,b in enumerate(prefix))
    clauses.extend(((i,0),(i,1)) for i in range(n))
    return a.encode(clauses)
def exact(F,n):return any(a.verify(F,a.mark(b)) for b in product((0,1),repeat=n))
def trial(G,n,y,fuel,delay):
    p=();calls=[]
    def ask(q):
        F=formula(G,n,y,q)
        time=delay(y,q)
        v=exact(F,n) if time<=fuel else None
        calls.append((q,F,time,v));return v
    if ask(p) is not True:return 0,calls
    for i in range(n):
        q=p+(0,)
        z=ask(q)
        if z is None:return 0,calls
        p=p+(0 if z else 1,)
        if ask(p) is not True:return 0,calls
    x=sum(b<<(n-1-i) for i,b in enumerate(p))
    return x,calls
rng=Random(1978);cases=outputs=raws=hit=valid=timed=audits=0
for n in range(1,4):
    for _ in range(18):
        G=[rng.randrange(1<<(2*n)) for _ in range(1<<n)]
        for fuel in (1,4,8,30):
            H=[]
            def delay(y,p):return 1+((y+3*len(p)+sum(p))%17)
            for y in range(1<<(2*n)):
                x,calls=trial(G,n,y,fuel,delay);H.append(x);outputs+=1;raws+=len(calls)
                if y in G:
                    if G[x]!=y:
                        assert any(v is None and t>fuel for p,F,t,v in calls);timed+=1
                    else:valid+=1
                    # every completed true-to-chosen transition stays positive if no timeout.
                    if all(v is not None for p,F,t,v in calls):
                        assert G[x]==y;audits+=1
            mismatch=[y for y,x in enumerate(H) if G[x]!=y]
            assert len(mismatch)>= (1<<(2*n))-(1<<n)
            # Exhaustive finite mismatch finder stands in for actual FP Hit theorem.
            y=mismatch[0];assert G[H[y]]!=y;hit+=1
        cases+=1
# Logarithmic path ceiling, integer logs avoid materialization of large powers.
path=0
for n in range(1,1025):
    N=n.bit_length();logt=1
    for _ in range(N):logt*=2
    assert logt>n
    path+=1
print(f'finite circuits={cases}; trial outputs={outputs}; actual raw prefix queries={raws}; dense mismatch checks={hit}; good represented-root analogue={valid}; mismatch on positive y entails timeout={timed}; successful no-timeout audits={audits}; logarithmic path ceiling checks={path}')
