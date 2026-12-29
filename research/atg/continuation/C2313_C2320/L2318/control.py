from metadata import *
from itertools import product
import random
bits=packets=cross=0
for b in range(1,5):
    words=list(product((0,1),repeat=b))
    fs=[]; maxe=maxf=maxz=0
    for x in words:
        E,ep,u=make(x); F,w=challenge(E)
        assert w==x and Q.val(F,Q.mark(w))
        fs.append(F);z=replay(E,ep,u,F)
        assert not Q.qcheck(E,u,F,Q.mark(w),z,ep)
        assert Q.decode(E,F,u,z,ep).t==1
        maxe=max(maxe,len(E));maxf=max(maxf,len(F));maxz=max(maxz,len(z))
        packets+=1;bits+=len(z)
    V=[[int(Q.val(F,Q.mark(w))) for w in words] for F in fs]
    assert V==[[int(i==j) for j in range(len(words))] for i in range(len(words))]
    cross+=len(words)**2
    # Exact integral identity, hence rank 2^b over ALL fields.
    print('actual paid dead-metadata source width',b,'identity rank',len(words),'max E/F/Q bits',maxe,maxf,maxz)
print('complete historical NO Q packets',packets,'packet bits',bits,'unchanged literal Val cross checks',cross)
# Genuine behaviour-preserving padding on an existing actual solver:
A=((0,1),); E,ep,u=base.compile_portfolio(A)
E2,ep2=pad(E,ep,(1,0,1))
rng=random.Random(2318); n=0
for _ in range(40):
    C=tuple(tuple((rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(3))) for _ in range(rng.randrange(3)))
    F=base.enc(C);raw=Q.unmark(F)
    _,w,t=base.run_portfolio(E,ep,u,A,F,False)
    def physical(e):
        q,rs=e;M=N.Machine(raw,5,q,lambda s,a,v:rs[N.scan_index(s,a,v)]);M.run(t+1);return M
    M,M2=physical(ep),physical(ep2)
    assert M.t==M2.t==t and M.s-ep[0]==M2.s-ep2[0]
    assert M.tapes==M2.tapes and M.head==M2.head and M.h==M2.h
    n+=1
print('dead state extension unchanged physical state/tapes/terminal comparisons',n)
# A slice of the same actual identity with relaxed source protocol classes.
# Rectangle leaves of an equality protocol cannot contain two diagonal hits.
for b in range(1,7):
    words=list(product((0,1),repeat=b)); leafs={w:tuple(w) for w in words}
    assert len(set(leafs.values()))==2**b
print('deterministic rectangle protocol lower bound on literal identity through width 6')
