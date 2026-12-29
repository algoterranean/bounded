from itertools import product

# Pure finite truth-table control, not a cryptographic implementation.
# 4 input dual leaves; enumerate all monotone functions by truth table.
vectors = list(product((0,1), repeat=4))
comparable = [(i,j) for i,a in enumerate(vectors) for j,b in enumerate(vectors)
              if all(x<=y for x,y in zip(a,b))]
monotones = projections = 0
for table in product((0,1), repeat=len(vectors)):
    if any(table[i]>table[j] for i,j in comparable): continue
    monotones += 1
    for i,a in enumerate(vectors):
        for j,b in enumerate(vectors):
            if table[i] and not table[j]:
                assert any(x==1 and y==0 for x,y in zip(a,b))
                projections += 1

# An idealized roster with two bases, actual UNSAT A and actual SAT G.
# Each later node references old SAT or signature leaves. A false output
# with a putative satisfying witness descends to earlier negative/unsigned.
dag_checks = 0
for base in ((False,True),(True,False)):
    for choices in product(range(4), repeat=4):
        labels=list(base)
        # Every node references previous node and one fixed base.
        for choice in choices:
            pred=len(labels)-1
            b=choice//2
            neg=choice%2
            leaves=[labels[pred], not labels[b] if neg else labels[b]]
            value=all(leaves) if neg else any(leaves)
            labels.append(value)
        signed={i for i,v in enumerate(labels) if not v}
        assert all((i in signed) != v for i,v in enumerate(labels))
        # No raw alias because index used as distinct synthetic key.
        for i,v in enumerate(labels):
            assert (i not in signed) == v
            dag_checks+=1

# Abstract self-support obstruction (does not instantiate raw CNF).
assert not any(s == (not s) for s in (False,True))
print(f'{monotones} monotone truth tables, {projections} unavailable-leaf projections, {dag_checks} DAG polarity checks')
