from itertools import product
from random import Random
rng=Random(1723)
# Tiny explicit finite analogy: raw membership and actual accepted cert table.
# Safe(q) means no accepted negative certificates on actual positive keys.
# Test finite roster vs consolidated checker and adaptive answer consistency.
cases=0;adaptive=0;diag=0
for _ in range(400):
    N=8
    sat=[bool(rng.randrange(2))for i in range(N)]
    cert=[(not sat[i]) and bool(rng.randrange(2))for i in range(N)]
    hard=[not sat[i] and not cert[i]for i in range(N)]
    roster=[rng.randrange(N)for j in range(6)]
    selected=next((t for t in roster if not sat[t] and not cert[t]),None)
    assert (selected is None)==all(not hard[t]for t in roster)
    cases+=1
    # Two actual answer choices per successful key, one dummy per hard key.
    def first(f):return (0,0)if sat[f] else ((1,0)if cert[f]else (2,0))
    def second(f):return (0,1)if sat[f] else ((1,1)if cert[f]else (2,0))
    answers=[rng.choice((first(i),second(i)))for i in range(N)]
    # same key must keep same selected word across dependencies
    f0=rng.randrange(N);a0=answers[f0]; f1=(f0+a0[0]+a0[1]+1)%N
    f2=(f1+answers[f1][0]+answers[f1][1])%N
    assert answers[f0]==a0
    if not any(hard[f]for f in (f0,f1,f2)):
        for f in (f0,f1,f2):
            assert (answers[f][0]==0)==sat[f]
            assert (answers[f][0]==1)==cert[f]
        adaptive+=1
    # Negative-only coverage calibration: if a finite roster covers all actual
    # UNSAT with sound negative output, it computes complement membership.
    if all(sat[f] or cert[f]for f in range(N)):
        assert all(cert[f]==(not sat[f])for f in range(N))
        diag+=1
print('roster consolidation',cases,'consistent successful adaptive transcripts',adaptive,'negative classifier exact coverage rows',diag)
# Cost bound: a short witness selector's output polynomial in q+F,
# and fixed term composition keeps external polynomial length.
scales=0
for n in range(2,100):
 for j in range(1,8):
  for k in range(1,5):
    assert (n+n**j+2)**k <= n**((j+3)*k)
    scales+=1
print('fixed polynomial hull length comparisons',scales)
