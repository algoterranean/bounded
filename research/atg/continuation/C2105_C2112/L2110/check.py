"""Sparse advice-key oracle finite control; no random-oracle theorem simulation."""
import itertools,random
rng=random.Random(2110)
stats=dict(random_worlds=0,actual_toy_runs=0,replays=0,blocked_keys=0,
           future_queries=0,shortcut_queries=0,untouched_fields=0,padding_checks=0,
           query_count_inequalities=0)
def address(n,i,key,x):
    assert 0<=key<(1<<(n*n)) and 0<=x<(1<<n)
    return ('S',n,i,key,x)
# Two ordinary toy deterministic oracle programs. Both inspect their own
# proposed keyed shortcut tables, including a self-negating candidate, and
# attempt future-stage writes. Actual oracle queries are tracked.
def run(i,n,x,ask):
    q=address(n,i,0,x);a=ask(q)
    q2=address(n,i,1,(x+1)%(1<<n));b=ask(q2)
    q3=address(n+1,i,x%4,x);c=ask(q3)
    q4=address(max(2,n-1),i,0,x%(1<<max(2,n-1)));d=ask(q4)
    r=ask(('R',n,i,x))
    if i==0:return (not a) ^ b ^ c ^ d ^ r
    return (a and not b) ^ c ^ r
for _ in range(20):
    R={('R',n,i,x):bool(rng.getrandbits(1)) for n in range(2,7)
       for i in range(2) for x in range(1<<n)}
    S={};queried=set();records=[];keys={}
    for n in (2,3,4,5,6):
        def ask(q):
            queried.add(q)
            return S.get(q,False) if q[0]=='S' else R.get(q,False)
        vals={}
        for i in range(2):
            for x in range(1<<n):
                v=run(i,n,x,ask);vals[i,x]=v;records.append((i,n,x,v))
                stats['actual_toy_runs']+=1
        stats['future_queries']+=sum(q[0]=='S' and q[1]>n for q in queried)
        for i in range(2):
            blocked={q[3] for q in queried if q[0]=='S' and q[1]==n and q[2]==i}
            key=next(k for k in range(1<<(n*n)) if k not in blocked)
            keys[n,i]=key;stats['blocked_keys']+=len(blocked)
            assert key not in blocked
            for x in range(1<<n):
                q=address(n,i,key,x)
                assert q not in queried
                S[q]=vals[i,x];stats['untouched_fields']+=1
        # Earlier runs including attempted future queries remain exact.
        for i,k,x,v in records:
            assert run(i,k,x,lambda q:S.get(q,False) if q[0]=='S' else R.get(q,False))==v
            assert S[address(k,i,keys[k,i],x)]==v
            stats['replays']+=1;stats['shortcut_queries']+=1
    stats['random_worlds']+=1
# Conservative cumulative query count, integer exponents; no allocation
# of astronomical 2^(j*n) query logs in these mathematical diagnostics.
for j in range(2,50):
    for n in (8*j+32,12*j+50,20*j+100):
        Q=n*j*(1<<((j+1)*n))
        assert Q < 1<<(n*n)
        stats['query_count_inequalities']+=1
    k=int(j**.5)
    for c in range(1,k+1):
        assert k*c<=j
        for N in (2,5,11):
            assert N<=N**c and (N**k)**c<=N**j
            stats['padding_checks']+=1
print(stats)
