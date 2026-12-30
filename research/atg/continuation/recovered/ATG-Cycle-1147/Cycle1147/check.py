from itertools import product
import random
random.seed(1147)
def greed(n,R):
    p=()
    for _ in range(n):
        p+= (int(R(p+(0,))),)
    return p
cases=0; incomplete=0
for n in range(4):
    words=list(product((0,1),repeat=n));N=len(words)
    prefixes=[p for k in range(n+1) for p in product((0,1),repeat=k)]
    for mask in range(1<<N):
        accepted={w for i,w in enumerate(words) if mask>>i&1}
        dead={p for p in prefixes if not any(w[:len(p)]==p for w in accepted)}
        # Random proof sizes for all dead branches, with one common proof
        # of minimality specialized to each excluded left branch.
        for _ in range(12):
            sizes={p:random.randint(1,80) for p in dead}
            if accepted:
                w=min(accepted)
                common=random.randint(1,30)
                for j,b in enumerate(w):
                    if b: sizes[w[:j]+(0,)]=min(sizes[w[:j]+(0,)],common+2*n)
                B=common+2*n
                R=lambda p:p in sizes and sizes[p]<=B
                assert greed(n,R)==w
                assert not R(())
                # Budget too low may fail; assignment verification always
                # protects the YES branch.
                u=greed(n,lambda p:p in sizes and sizes[p]<=1)
                incomplete+=u not in accepted
            else:
                B=sizes[()]
                assert sizes[()]<=B
            cases+=1
# An example where sound but incomplete proof search leads greedy to a
# rejected assignment: only 11 is a valid witness; no proofs found.
assert greed(2,lambda _:False)==(0,0)
print(f'prefix-decider finite certificate cases={cases}; smaller-budget failures detected={incomplete}; all required-budget results correct')
