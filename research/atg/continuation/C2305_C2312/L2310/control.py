from descriptor import *
from itertools import product
import random
rng=random.Random(2310)
# Three paid descriptors including the empty portfolio.
tests=bits=passes=0
for A in ((),((1,),),((0,1),(1,0,1))):
    E,ep,u=compile_desc(A)
    print('native descriptor charge',sum(2*len(p)+2 for p in A),'q',ep[0],'code_bits',len(E),'degree',len(Q.unmark(u)))
    # Every satisfiable unit-only formula solved by first-occurrence if no
    # earlier periodic witness accepts, including widths larger than q.
    for cs in ((),(((0,1),),),(((0,1),),((2,0),)),(((1,1),),((1,0),)),((),)):
        F=enc(cs);z,w,t=run(E,ep,u,A,F);bits+=len(z);tests+=1
        if w is not None:
            assert Q.qcheck(E,u,F,Q.mark(w),z,ep);passes+=1
    # Actual literal Q guard against old escape, smaller width full packet
    # plus arbitrary native terminal width q+1 (large packets deliberately skipped).
    F=enc((((ep[0],1),),));_,w,t=run(E,ep,u,A,F,False)
    assert w is not None and len(w)==ep[0]+1
    print('old q-unit escape eliminated at width',len(w),'steps',t)
    F,w0=diagonal(A);assert Q.val(F,Q.mark(w0))
    z,w,t=run(E,ep,u,A,F);bits+=len(z);tests+=1
    assert w is None and not Q.qcheck(E,u,F,Q.mark(w0),z,ep)
    print('actual descriptor diagonal',len(w0), 'witness bits',len(z),'packet bits',t,'steps')
    # Random short raw formulas and all tiny bitstrings (including malformed).
    for r in range(100):
        cs=tuple(tuple((rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(4))) for _ in range(rng.randrange(5)))
        run(E,ep,u,A,enc(cs),False)
    for n in range(9):
        for raw in product((0,1),repeat=n):run(E,ep,u,A,Q.mark(raw),False)
    # Exact first occurrence semantics with opposing units, all widths 1..5.
    for n in range(1,6):
        for w in product((0,1),repeat=n):
            F=enc(tuple(((i,b),) for i,b in enumerate(w)))
            _,w1,_=run(E,ep,u,A,F,False);assert tuple(w1)==w
print('historical full Q',tests,'packet bits',bits,'passing original YES challenges',passes,'additional raw terminal comparisons',3*(100+sum(2**i for i in range(9))+sum(2**i for i in range(1,6))))
