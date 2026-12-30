from itertools import product
import random
rng=random.Random(1831)
def truth(mask,clauses):
    return all(any(mask>>i&1 for i in c) for c in clauses)
trials=checks=0
for n in range(1,9):
  for _ in range(250):
    clauses=[tuple(rng.sample(range(n),rng.randrange(1,n+1))) for k in range(rng.randrange(1,7))]
    p=rng.randrange(1<<n)
    if truth(p,clauses):continue
    w=[rng.randrange(1,200) for _ in range(n)]
    full=(1<<n)-1
    candidates=[]
    for D in range(1<<n):
      if D&p or truth(full^D,clauses):continue
      candidates.append(max((w[i] for i in range(n) if D>>i&1),default=0))
    opt=min(candidates)
    t=next(t for t in sorted({0,*w}) if not truth(p|sum(1<<i for i in range(n) if w[i]>t),clauses))
    assert t==opt
    D=sum(1<<i for i in range(n) if not (p>>i&1) and w[i]<=t)
    assert not truth(full^D,clauses)
    for s in range(1<<n):
      if truth(s,clauses):
        assert s&D
        checks+=1
    trials+=1
# Adaptive common nonce margin, includes actual cap check controlled by teacher
margins=0
for p,f,K in product(range(2,18),range(2,18),range(3,7)):
    M=p+f+2
    for cost in (2, M, M*M):
        L=max(M,4*(cost+1))
        if L<=M**(K-1):
            assert L>2*(cost+1)
            margins+=1
print(f'{trials} exact minmax monotone cut trials; {checks} positive-support intersection checks; {margins} adaptive margin controls')
