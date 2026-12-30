import random
from itertools import product
r=random.Random(1184)
checks=0
for _ in range(20000):
    b=r.randint(1,30); a=r.randint(0,b//2)
    m=r.randint(0,20); lam=r.randint(0,20)
    t=m+lam
    assert 2**lam * 2**m*a**t<=b**t
    checks+=1
    L=r.randint(0,500); overhead=r.randint(1,30); count=r.randint(1,500)
    M=overhead*(count*(L+1)+1)-1
    assert M//(overhead*(L+1)+1)<=count+overhead
    checks+=1
# Exact independent-tuple union count for small random families.
for _ in range(500):
    b=r.randint(2,6); t=r.randint(1,5)
    codes=r.randint(1,8)
    success=[set(r.sample(range(b),r.randint(0,b//2))) for _ in range(codes)]
    covered=sum(any(all(i in S for i in tup) for S in success)
                  for tup in product(range(b),repeat=t))
    assert covered<=sum(len(S)**t for S in success)
    assert 2**t*covered<=codes*b**t
    checks+=2
# Prefix trie plus witness-output chains: linear state budget.
for _ in range(2500):
    t=r.randint(1,40); words={}
    for j in range(t):
        n=r.randint(1,40); f=''.join(r.choice('01') for _ in range(n))
        words[f]=''.join(r.choice('01') for _ in range(r.randint(0,n)))
    pref={f[:i] for f in words for i in range(len(f)+1)}
    states=len(pref)+sum(len(w)+3 for w in words.values())
    assert states<=1+sum(2*len(f)+3 for f in words)
    checks+=1
print(f'{checks:,} finite controls passed')
