"""Actual positive-only cyclic monotone NP rule closure; tiny validation only."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import N
# 0 root, 1 needs 0, 2/3 cyclic but seeded by 1, 4 contradiction,
# 5 unseeded positive self-loop, 6 seeded either 3 or 5.
n=7
rules=((0,), (1,), (2,8), (4,), (8,), (32,), (8,32))
@lru_cache(None)
def raw(i,S):
    f=[[(0,True)],[(0,False),(1,True)]]
    if not any(S&a==a for a in rules[i]):f.append([(1,False)])
    if i==4:f.append([(0,False)])
    # Exact changed literal source includes state-index-specific tautologies.
    for j in range(n):
        f.append([(0,True),(0,False)] if S>>j&1 else [(0,False),(0,True)])
    f += [[(1,False),(1,True)]]*(i+1)
    return N.encode_formula(f)

@lru_cache(None)
def witness(i,S):
    return next((w for w in product((0,1),repeat=2)if N.raw_verify(raw(i,S),w)),None)

def valid(chain):
    S=0
    for i,w in chain:
        assert S>>i&1==0 and N.raw_verify(raw(i,S),w)
        S|=1<<i
    return S

def closed(S):
    return all(S>>i&1 or witness(i,S) is None for i in range(n))

def run():
    # Enumerate all true finite positive-only derivation states, retaining
    # predecessor records; this tiny independent ambient enumeration is not
    # the object S2 existence proof.
    states={0:()}
    todo=[0]
    while todo:
        S=todo.pop()
        for i in range(n):
            if S>>i&1:continue
            w=witness(i,S)
            if w is None:continue
            T=S|1<<i
            trial=states[S]+((i,w),)
            assert valid(trial)==T
            if T not in states:states[T]=trial;todo.append(T)
    S=max(states,key=int.bit_count);chain=states[S]
    assert closed(S)
    checks=0
    for T in range(1<<n):
        for i in range(n):
            w=witness(i,T)
            if w is not None:
                for U in range(1<<n):
                    if T&~U==0:
                        assert N.raw_verify(raw(i,U),w)
                        checks+=1
        if not closed(T):continue
        # actual first-addition outside closed set would contradict. Check all
        # closed sets, not merely reachable states.
        assert S&~T==0
    mask=[]
    for y in range(1<<n):
        ans=y&~S==0
        assert ans==any(y&~t==0 for t in states)
        mask.append(ans)
    lo=0;hi=(1<<n)-1
    assert mask[lo] and not mask[hi]
    while hi-lo>1:
        mid=(hi+lo)//2
        if mask[mid]:lo=mid
        else:hi=mid
    assert mask[lo] and not mask[hi]
    print('actual cyclic least fixed point',S,'derived atoms',tuple(i for i,w in chain),
          'native feasible states',len(states),'closed states',sum(closed(T)for T in range(1<<n)),
          'upward Val transport',checks,'uniform acceptance',len(mask),'boundary',lo,hi)
    # The threshold is physically paid by a unary score range. Maximum chain
    # length recovered from adjacent true/false of actual existence.
    A=[any(t.bit_count()>=k for t in states) for k in range(n+2)]
    k=next(j for j in range(n+1)if A[j] and not A[j+1])
    assert k==len(chain)
    print('actual paid length frontier',k,k+1,'native query rows',raw.cache_info().misses)
run()
