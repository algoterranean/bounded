from canon import *
from random import Random
from dataclasses import replace
rng=Random(3266);basebits=probe=powbits=hugeprobe=onlygate=0
for raw,assignment in [(tuple(N.encode_formula([])),()),(tuple(N.encode_formula([[(0,True)]])),(1,))]:
    p=Plan(raw,1);sigma=p.eval(assignment);terms=reference_base(p,sigma);ref=W.mark(P.pack(terms))
    assert len(ref)==p.length
    for i,v in enumerate(ref):
        assert p.bit(i,sigma)==v
        basebits+=1
    for i,x in enumerate(assignment):
        z=p.witness_probe(i);assert p.labels(z)[0]==V(i) and p.bit(z,sigma)==x;probe+=1
    print('actual canonical base raw',len(raw),'side',p.n,'terms',p.k,'bits',len(ref),flush=True)
# Fixed power j=2 safe scalar s enormous relative tiny actual base; do not
# allocate full CP, compare exact reference factors by independently chosen
# tuple of base terms/coordinates. For j=7 same exact direct address test.
for j in (2,7,31):
    raw=tuple(N.encode_formula([[(0,True)]]));p=Plan(raw,j);sigma=p.eval((1,))
    # Generate selected reference core/base factors directly from prior ST;
    # enormous scalar slot count allocated neither tensor nor factor word.
    R=ST.compile_system(p.D.eqs);w=P.unpack(R.witness(sigma,U.mul2),R.dim)
    def ref(t,a,h):
        if t<p.kcore:return w[t][a][h] if h<len(w[t][a])else 0
        if t<p.k0:return int(h==(p.a0+t-p.kcore if a<2 else p.c0))
        return int(h==p.c0+1+t-p.k0)
    for _ in range(250):
        ts=[rng.randrange(p.k)for _ in range(j)]
        hs=[rng.randrange(p.n)for _ in range(j)];ax=rng.randrange(3)
        ti=A.flat(tuple(ts),p.k);hi=A.flat(tuple(hs),p.n)
        i=ti*3*p.N+ax*p.N+hi
        assert p.bit(i,sigma)==int(all(ref(t,ax,h)for t,h in zip(ts,hs)))
        assert len(p.labels(i))<=j
        powbits+=1
    # Planted correlated nonzero reference bits (uniform probes mostly zero).
    for _ in range(100):
        ax=rng.randrange(3);ts=[];hs=[]
        for z in range(j):
            t=rng.randrange(p.k)
            if t<p.kcore:
                ss=[h for h,b in enumerate(w[t][ax])if b];h=rng.choice(ss)
            elif t<p.k0:h=p.a0+t-p.kcore if ax<2 else p.c0
            else:h=p.c0+1+t-p.k0
            ts.append(t);hs.append(h)
        i=A.flat(tuple(ts),p.k)*3*p.N+ax*p.N+A.flat(tuple(hs),p.n)
        assert p.bit(i,sigma)==1
        powbits+=1
    i=p.witness_probe(0);assert p.bit(i,sigma)==1 and p.labels(i)[0]==V(0)
    assert all(v==C1 for v in p.labels(i)[1:]);probe+=1
    print('symbolic powered j',j,'side bits',p.N.bit_length(),'length bits',p.length.bit_length(),'witness address bits',i.bit_length(),flush=True)
# Native actual first-terminal history rebuilder, YES unique raw, NO
# arbitrary unused assignment field changed, canonical dummy erases it.
def machine(yes):
    rows=[]
    for _ in range(4*3**5):rows.append(Q.N.Row(1 if yes else 2,(0,)*5+(1,)+(1,)*5))
    return Q.N.serialize(rows,1,5)
for yes in (True,False):
    raw=tuple(N.encode_formula([[(0,True)]] if yes else [[]]))
    E=machine(yes);q,rows=Q.N.parse(E,5);M=Q.N.Machine(raw,5,q,lambda s,a,w:rows[Q.N.scan_index(s,a,w)])
    R=[Q.snap(M)];M.step();R.append(Q.snap(M))
    c=Q.build(E,raw,R,2,(1,)if yes else (1,0,1))
    Fm=Q.mark(raw);u=Q.mark((1,1));ch=Q.mark(())
    assert Q.check_q(E,Fm,u,ch,c)
    z=canonical_native(E,Fm,u,ch,c)
    assert z.trace==c.trace and z.clock==c.clock and z.t==c.t
    if yes:assert z.assignment==c.assignment
    else:assert z.assignment==Q.mark(()) and c.assignment!=z.assignment
print('exact base CP bits',basebits,'symbolic powered references',powbits,'direct witness probes',probe,'actual native Q canonicalizations',2,flush=True)
# One canonical CP bit can depend on many independent original witness bits:
# actual long positive native clause with last witness bit fixed 1. Its
# prefix falsifier product equals AND of first m complemented bits.
m=8;raw=tuple(N.encode_formula([[(i,True)for i in range(m+1)]]));p=Plan(raw,2)
inputs=[(0,)*m+(1,)]+[tuple(int(i==j)for i in range(m))+(1,)for j in range(m)]
sigmas=[p.eval(x)for x in inputs]
g=next(w for op,w,u,v in p.D.gates if op=='mul' and sigmas[0][w]==1 and all(s[w]==0 for s in sigmas[1:]))
i=p.gate_probe(g)
assert p.labels(i)==(V(g),C1)
assert [p.bit(i,s)for s in sigmas]==[1]+[0]*m
print('single actual CP read gate',g,'independent witness-coordinate flips',m,'all witnesses SAT; black-box input probes necessary',m,flush=True)
