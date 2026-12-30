"""Finite logical and physical-size recurrence controls."""
from itertools import product
checks=counterexamples=0
for q in (1,2,3):
    prefixes=[p for i in range(q) for p in product((0,1),repeat=i)]
    full=list(product((0,1),repeat=q))
    for table in product((0,1),repeat=len(prefixes)):
        S=dict(zip(prefixes,table))
        for raw in product((False,True),repeat=4):
            def mat(u,r):return raw[2*u+r]
            wins=all(any(mat(S[path[:i]],path[i]) for i in range(q)) for path in full)
            for response in product((1,2,3),repeat=q):
                B=[set(r for r in (0,1) if mask & (1<<r)) for mask in response]
                C=[set(S[p] for p in prefixes if len(p)==i and all(r in B[j] for j,r in enumerate(p))) for i in range(q)]
                counterbound=all(all(mat(u,r) for r in (0,1)) or any(not mat(u,r) for r in B[i]) for i in range(q) for u in C[i])
                if not counterbound:continue
                overall=set().union(*C)
                success=any(all(mat(u,r) for r in (0,1)) for u in overall)
                assert not wins or success
                if not success:
                    paths=[path for path in full if all(r in B[i] and not mat(S[path[:i]],r) for i,r in enumerate(path))]
                    assert paths
                    counterexamples+=1
                checks+=1
recurrence=0
for A,q,e,d in product(range(3,9),range(1,3),range(1,4),range(1,4)):
    if q+1>A:continue
    E=1
    for i in range(q):
        D=(E+1)*d
        assert (A+q*A**E)**d<=A**D
        E2=(D+1)*e
        assert (A+A**D)**e<=A**E2
        E=max(E,E2)
        recurrence+=1
clips=0
for p,w,pc,wc,accept,falsify,elig in product(range(4),range(4),range(4),range(4),(False,True),(False,True),(False,True)):
    # Guards constrain positive tests; dummy length zero.
    a=accept and p<=pc
    f=falsify and w<=wc
    pp=p if p<=pc else 0
    ww=w if w<=wc else 0
    assert pp<=pc and ww<=wc
    if a:assert pp==p
    if f:assert ww==w
    # A valid original field is unchanged; if clipped, its test may
    # be true or false, as actual dummy semantics permits.
    ap=a if pp==p else True
    fp=f if ww==w else True
    if not (elig and not a and not f):assert not(elig and not ap and not fp)
    clips+=1
print("stage-specific signed games",checks,"constructed bounded bad paths",counterexamples)
print("physical recurrence inequalities",recurrence,"capped field combinations",clips)
