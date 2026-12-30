from itertools import product, permutations
lookup_checks=0
for order in permutations(range(4)):
    for response in product(range(3), repeat=4):
        table=list(zip(order,response))
        for q,v in table:
            assert next(x for k,x in table if k==q)==v
            lookup_checks+=1
dual=0
for covered,verified in product((False,True),repeat=2):
    if covered==verified:
        assert (not covered)==(not verified)
        dual+=1
thresholds=0
for ts in product(range(6),repeat=4):
    b=max(ts)
    assert all(t<=b for t in ts)
    thresholds+=1
# Finite interpolation can encode a correct response table and a
# counterexample table on an externally sampled list domain.
two_tables=0
for good in product((False,True),repeat=8):
    rows=[good[2*i:2*i+2] for i in range(4)]
    if all(any(row) and not all(row) for row in rows):
        response=dict((i,next(j for j in range(2) if rows[i][j])) for i in range(4))
        bad=dict((i,next(j for j in range(2) if not rows[i][j])) for i in range(4))
        assert all(rows[i][response[i]] and not rows[i][bad[i]] for i in range(4))
        two_tables+=1
print(f'{lookup_checks} finite lookup cases; {dual} selector truth assignments; {thresholds} common threshold cases; {two_tables} dual table profiles')
