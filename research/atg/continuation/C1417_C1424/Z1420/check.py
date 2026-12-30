from itertools import product

def pass_q(yes, valid, witness):
    return witness if yes else not valid

cells=0
for recognized, submitted, cached, same, v2, old_y, old_w in product((False,True), repeat=7):
    # Certified negative on queried first key; if same, also on second.
    if recognized and (submitted or cached or (same and v2)):
        continue
    fy = not recognized and (submitted or cached)
    assert pass_q(fy,submitted,fy)
    up = same and not fy and v2
    if up:
        assert not recognized and not submitted and not cached
    if pass_q(old_y,v2,old_w) and not up:
        assert pass_q(fy if same else old_y,v2,fy if same else old_w)
    cells+=1

# Four tables over two genuinely positive witness classes; third class is negative.
# For every possible deterministic adaptive choice of first class, supplied first
# witness, and later valid upgrade request (adjusted to actual satisfiability).
# Every recompile may choose totally different class based on current table.
catalogs=0; visits=0; max_repairs=0
for chooser in product(range(3), repeat=4):
    for first in product((0,1), repeat=4):
        for later in product((0,1), repeat=4):
            for negative_guard in product((0,1),repeat=4):
                table=0; steps=0
                while True:
                    key=chooser[table]
                    sat=key<2
                    a=negative_guard[table] and not sat
                    submitted=first[table] and sat
                    cached=sat and bool(table & (1<<key))
                    yes=not a and (submitted or cached)
                    assert pass_q(yes,submitted,yes)
                    upgrade=later[table] and sat and not yes
                    visits+=1
                    if not upgrade:
                        break
                    assert not cached and not submitted and not a
                    old=table
                    table |= (1<<key)
                    assert old!=table
                    steps+=1
                    assert steps<=2
                max_repairs=max(max_repairs,steps)
                catalogs+=1
print(f'{cells} local lift cells; {catalogs} adaptive tables, {visits} actual visits, max repairs {max_repairs}')
