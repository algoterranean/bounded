"""Actual fixed-profile native CNFs for adaptive switch/payload queries.
Uses polynomial count DP and gate equations, not a general compiler proof."""
from pathlib import Path
from itertools import product,permutations
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import CNF,N

def key(h):
    # Actual literal raw payload: true iff parity even, then independent
    # tautological ordering tags each complete tentative prefix.
    f=[[(0,True)]]
    if sum(h)%2:f.append([(0,False)])
    f+=([[(0,True),(0,False)] if bit else [(0,False),(0,True)]for bit in h])
    return N.encode_formula(f)

def switch(j):
    # Distinct always-satisfiable keys of canonical shape.
    return N.encode_formula([[(0,True)]]+[[(0,True),(0,False)]]*(j+1))

def compile_profile(d,a,b):
    # input h[0:d], positive switch witness bits w[0:d], reply c and witness z
    C=CNF(2*d+2);c=2*d;z=c+1
    for j in range(d):C.clauses.append([(j,False),(d+j,True)])
    # fixed polynomial DP for exact positive reply count
    def NOT(x):return C.XOR(x,C.one)
    def OR(x,y):return C.XOR(C.XOR(x,y),C.AND(x,y))
    dp=[C.one]+[C.zero]*d
    par=C.zero
    for j in range(d):
        dp=[OR(C.AND(dp[k],NOT(j)),C.AND(dp[k-1],j) if k else C.zero)
            for k in range(d+1)]
        par=C.XOR(par,j)
    C.clauses.append([(dp[a],True)])
    C.clauses.extend([[(c,False),(par,False)],[(c,False),(z,True)],[(c,bool(b))]])
    C.clauses.extend([[(i,True),(i,False)]for i in range(C.next)])
    return C,N.encode_formula(C.clauses)

def genuine(d,h,w,c,z):
    return all(not bit or N.raw_verify(switch(j),(w[j],))
               for j,bit in enumerate(h)) and (not c or N.raw_verify(key(h),(z,)))

checks=good=profilecases=chosen=0
for d in (1,2,3):
    table={}
    for a,b in product(range(d+1),(0,1)):
        C,raw=compile_profile(d,a,b);profilecases+=1
        for v in product((0,1),repeat=C.nb):
            h=v[:d];w=v[d:2*d];c,z=v[-2:]
            want=genuine(d,h,w,c,z) and sum(h)==a and c==b
            out=C.eval(v);ok=N.raw_verify(raw,out)
            assert ok==want;checks+=1
            if ok:
                assert C.literal_gate_check(out)
                table[(a,b)]=v;good+=1
    a,b=max(table);v=table[(a,b)];h=v[:d]
    assert h==(1,)*d and a==d and b==int(d%2==0)
    assert bool(b)==any(N.raw_verify(key(h),(z,))for z in (0,1))
    chosen+=1
# Exponential literal payload union versus each monotone marking trajectory.
d=5;union=set();maximum=0
for order in permutations(range(d)):
    bits=[0]*d;keys={key(bits)}
    for i in order:bits[i]=1;keys.add(key(bits))
    maximum=max(maximum,len(keys));union.update(keys)
assert maximum==d+1 and len(union)==2**d
# Monotone threshold reply masks at arbitrary sampled points.
thresholds=0
for m in range(1,6):
    for qs in __import__('itertools').combinations(range(9),m):
        S={tuple(int(y<=b)for y in qs)for b in range(8)}
        assert len(S)<=m+1;thresholds+=1
print('actual profile CNFs',profilecases,'assignment comparisons',checks,'genuine feasible',good,'chosen exact profiles',chosen)
print('literal payload union',len(union),'max per monotone trajectory',maximum,'threshold mask controls',thresholds)
