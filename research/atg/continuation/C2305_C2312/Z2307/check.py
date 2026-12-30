from descriptors import *
from itertools import product,combinations
import random
rng=random.Random(2307)
D=(((),(0,)),((),(1,)),((),(0,1)),((1,0),(0,1)))
for d in D:
    E,ep,u=compile((d,))
    for n in range(1,9):
        F=enc([[(i,v)] for i,v in enumerate(expand(d,n))])
        z,w,t=run(E,ep,u,(d,),F,full=(d==D[0] and n==1) or (d==D[3] and n==3))
        assert w==expand(d,n)
        if z is not None:
            assert Q.qcheck(E,u,F,Q.mark(w),z,ep)
            print("full actual descriptor Q packet bits",len(z),"width",n,flush=True)
# source-specific fixed modular basis. Active keys actual code-dependent q-unit.
# Two constant streams; all literal positive/negative unit queries have a
# width-one index in the descriptor automaton, arbitrary true witness width.
C=D[:2];E,ep,u=compile(C)
q=ep[0]
F=enc([[(q,1)]])
z,w,t=run(E,ep,u,C,F,False)
assert w==(1,)*(q+1) and Q.val(F,Q.mark(w))
print('old uniform q-unit escape now passes',q,'expanded width',len(w),'descriptor cost',sum(map(cost,C)),'physical steps',t,flush=True)
G=enc([[(q,0)]])
z0,w0,t0=run(E,ep,u,C,G,False)
assert w0==(0,)*(q+1) and Q.val(G,Q.mark(w0))
print('opposite q-unit passes','physical steps',t0,flush=True)
# actual raw controls, including malformed and exact width host transfer.
nchecks=0
A=D
E,ep,u=compile(A)
for n in range(0,10):
    for j in range(16):
        F=enc([[(rng.randrange(max(1,n)),rng.randrange(2)) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(0,4))])
        run(E,ep,u,A,F,False);nchecks+=1
        x=tuple(Q.unmark(F))
        if x:
            run(E,ep,u,A,Q.mark(x[:-1]),False);nchecks+=1
for j in range(90):
    x=[rng.randrange(2) for _ in range(rng.randrange(0,40))]
    run(E,ep,u,A,Q.mark(x),False);nchecks+=1
print('raw physical replay terminal controls',nchecks,flush=True)
# Sparse literal activated relation: exact rank 2 over all primes,
# while using any literal assignment columns for n distinct widths requires >=n.
for p in (2,3,5):
    F=[enc([[(i,b)]]) for i in range(8) for b in (0,1)]
    M=[[int(relate(f,d)) for d in D[:2]] for f in F]
    assert M==[[1,0],[0,1]]*8
    # opposite sign paired rows at every width, both descriptors needed
    for i in range(8):
        words=[w for j in range(i+2) for w in product((0,1),repeat=j)]
        assert all(not Q.val(F[2*i],Q.mark(w)) or len(w)==i+1 for w in words)
        assert all(not Q.val(F[2*i+1],Q.mark(w)) or len(w)==i+1 for w in words)
print('actual descriptor rank 2 vs explicit literal width blocks rank >=16, max width 8',flush=True)
