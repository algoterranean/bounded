from itertools import product
import periodic as C
Q=C.Q
ports=[[],[(0,)],[(1,)]]
data=[]
for a in ports:
    E,ep,u=C.compile_portfolio(a)
    q=ep[0]
    # Actual original L2302 code-inspecting W against new compiler.
    F=C.enc([[(q,1)]])
    w=Q.mark((1,)*(q+1))
    assert Q.val(F,w)
    z,s,t=C.run_portfolio(E,ep,u,a,F)
    actual=Q.qcheck(E,u,F,w,z,ep)
    assert actual==(a==[(1,)])
    data.append((F,z,q))
    for bit in (0,1):
        induced=Q.mark((bit,)*(q+1))
        c=1-bit
        assert (1-c)==Q.val(F,induced)
print('actual code-inspecting q-unit activations',len(data),
      'Q bits',sum(len(z) for _,z,_ in data),'widths',[q+1 for _,_,q in data],
      'fit seed cost',4)
rawchecks=0
for A in ([(0,1)],[(1,0,1)],[(0,),(1,)],[(0,1),(1,0)]):
    E,ep,u=C.compile_portfolio(A)
    for f in ([[]],[],[[(0,0)]],[[(2,1)]],[[(0,0),(4,1)]],
              [[(0,1)],[(1,0)],[(5,1)]],[[(1,1),(3,0)],[(4,0)]]):
        F=C.enc(f)
        _,w,t=C.run_portfolio(E,ep,u,A,F,False)
        width=1+max((i for cl in f for i,b in cl),default=-1)
        exp=[tuple(seed[j%len(seed)] for j in range(width)) for seed in A]
        assert (w is not None)==any(Q.val(F,Q.mark(v)) for v in exp)
        rawchecks+=1
    # New escape has dedicated known easy witness 0^m1. Use maximum legal seed
    # period on this finite descriptor, then actual code q for uniform W.
    q=ep[0]
    assert q>=max(map(len,A))
    F=C.enc([[(j,0)] for j in range(q)]+[[(q,1)]])
    exact=(0,)*q+(1,)
    assert Q.val(F,Q.mark(exact))
    assert all(not Q.val(F,Q.mark(tuple(seed[j%len(seed)] for j in range(q+1)))) for seed in A)
    _,w,t=C.run_portfolio(E,ep,u,A,F,False)
    assert w is None
    rawchecks+=1
print('literal native periodic scanner and explicit new q-period escape comparisons',rawchecks)
# Compute actual clause errors from periodic seed residues, without
# expanding the lifted full witness in the shared factor.
from math import prod
from itertools import combinations
rows=checks=0
for m in (1,2,3,4):
    seeds=list(product((0,1),repeat=m))
    for shift in range(m):
        for a,b in product((0,1),repeat=2):
            # Distinct raw variable names may identify modulo the seed period.
            f=[[(shift,a),(shift+2*m,1-a)],[(shift+m,b)],[(shift+4*m,b)]]
            F=C.enc(f);width=1+max(j for cl in f for j,v in cl)
            # First clause is always satisfied by periodic lift. The two
            # identical reduced units contribute count 0 or 2.
            def cc(s): return sum(not any(s[j%m]==v for j,v in cl) for cl in f)
            for seed in seeds:
                lifted=tuple(seed[j%m] for j in range(width))
                assert cc(seed)==2*int(seed[shift]!=b)
                # Denominator-free root at 2; P(0)=2, choose Z/4.
                projected=(2-cc(seed))%4
                assert projected==2*int(Q.val(F,Q.mark(lifted)))
                assert projected==(2*(1-b)+2*(2*b-1)*seed[shift])%4
                checks+=1
            rows+=1
print('actual raw periodic-residue projected count rows',rows,'cross checks',checks)
