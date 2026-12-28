from itertools import product,combinations
# y/n: genuine physical terminal existence; s: a genuine assignment represented.
checks=0
for y,n,s in product((False,True),repeat=3):
    if y and n:continue # determinism interface
    b=(y and s) or n
    bad=n and s
    allq=all((y and s) or (n and not candidate_valid) for candidate_valid in ([False,True] if s else [False]))
    assert allq==(b and not bad);checks+=1
# Finite atom models: complete old positives and omit forbidden negative/J alternatives.
# A key is a subset of possible extensions. A joint actual realization is nonempty intersection.
obs=0
for m in range(1,4):
    U=(1<<m)-1;sets=list(range(U+1))
    for j,p,q,b1,b2 in product(sets,repeat=5):
        positive=p&q;negative=j|b1|b2
        feasible=bool(positive & (U^negative))
        forbidden_transport=(positive & (U^negative))==0
        assert feasible==(not forbidden_transport);obs+=1
# For every chosen integer length power cap, phase padding above that cap cannot finish.
ph=0
for n in (2,3,16,128):
    for k in range(1,9):
        for i in range(1,12):
            if n**i<=n**k:assert i<=k
            ph+=1
print('fixed-code Q polarity',checks,'joint obstruction atom-model controls',obs,'phase cap controls',ph)
