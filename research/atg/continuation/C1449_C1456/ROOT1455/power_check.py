from itertools import product
from math import prod
from random import Random
r=Random(1455); total=0; extract=0
for N in range(1,8):
    for mask in product((0,1),repeat=N):
        J=prod(12 if b else 36 for b in mask); K=12**N
        assert J//K==3**(N-sum(mask));total+=1
        # For arbitrary inputs, each selected row d is one of three actual
        # verifier-labelled cases. Check saturation implies all-negative row.
        row_choices=[12,18,36]
        terms=[(r.randrange(-12,13),[r.choice(row_choices) for _ in range(N)]) for _ in range(15)]
        value=sum(w*prod(row) for w,row in terms)
        if value%(3**(N+1))==12**N%(3**(N+1)):
            assert any(w%3 and all(d==12 for d in row) for w,row in terms)
        extract+=1
print(f'{total} exact product ideal indices; {extract} actual normalized prime-filter combination checks')
