from itertools import product
from random import Random
from math import comb
rng=Random(1115)
cases=0
for r in range(1,6):
    Z=list(product((0,1),repeat=r))
    for m in (2,3,5):
        for messages in (1,2,4,8):
            for _ in range(30):
                X=list(range(m)); A=list(range(messages))
                good={a:{x for x in X if rng.getrandbits(1)} for a in A}
                facts={(a,x):{i:rng.randrange(2) for i in range(r) if rng.getrandbits(1)}
                       for a in A for x in X}
                w=0; counts=0
                for x,z in product(X,Z):
                    viable=[a for a in A if x in good[a] and all(z[j]==b for j,b in facts[a,x].items())]
                    if viable:
                        a=rng.choice(viable)
                        # General weighted accounting: selected facts vary with input and message.
                        w+=2**len(facts[a,x]); counts+=1
                W=max(map(len,good.values()))
                assert w<=messages*len(Z)*W
                cases+=1
# Check our clipped-per-block count lies inside the older aggregate excess count.
rank_cases=0
for n,t,d in product(range(1,9),range(1,5),range(0,5)):
    clipped=sum(comb(n,k) for k in range(min(n,(n+d)//2)+1))**t
    aggregate=sum(__import__('math').prod(comb(n,k) for k in ks)
                  for ks in product(range(n+1),repeat=t)
                  if sum(max(0,k-n//2) for k in ks)<=t*d)
    assert clipped<=aggregate
    rank_cases+=1
print(f"PASS: {cases} joint variable-status encoding controls; {rank_cases} clipped/aggregate combinatorial bounds.")
