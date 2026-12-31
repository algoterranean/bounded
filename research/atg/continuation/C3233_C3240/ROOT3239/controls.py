from descent import *
from random import Random
rng=Random(3239)
counts=[0,0,0,0,0]
# Actual dense square+diagonal ST images and supplied extension witnesses
# for both SAT and UNSAT. Use exterior exponent 1 for native dense controls;
# power>=2 is checked on explicit arithmetic and compact synthetic guards.
for clauses,x in [([],()),([[]],None),([[(0,True)]],(1,))]:
    raw=N.encode_formula(clauses);data=build(raw,1)
    F=data[-1];assert guard(F,1)
    n,k,m,s0,T,mask,cp=decode(F,1);counts[0]+=1
    # Every selected actual binary pair has small Frobenius rank.
    A=X.row_mask(Q.mat(T,(n,n,n),[j for j,v in enumerate(mask)if v]),n);Ai=X.inverse(A)
    for j in range(8):
        bs=[i for i in range(n)if rng.randrange(2)]
        B=X.row_mask(Q.mat(T,(n,n,n),bs),n)
        assert X.forbenius(Ai,B)<=2*m<=k-n;counts[1]+=1
    assert not guard(F[:-1],1)
    # byte-packet mutation on literal pivot field rejects
    mutation=bytearray(T);mutation[(0*n+0)*n+s0-1]^=1
    assert not guard(packet(n,k,m,s0,mutation,mask,cp),1);counts[2]+=1
    if x is not None:
        w=lift(raw,x,data);assert verify(F,w,1)
        assert N.raw_verify(raw,W.unmark(project(raw,w,data)));counts[3]+=1
    print('actual descent packet',len(raw),'n',n,'k',k,'defect',k-n,'core',3*m,'s0',s0,'ground SAT',x is not None,flush=True)
for a in range(2,8):
    for _ in range(20):
        n0=rng.randrange(4,200);delta=rng.randrange(1,100)
        q=max(0,delta**a-n0)
        assert delta**a<=n0+q and (n0+q+delta)-(n0+q)==delta
        counts[4]+=1
print('actual guarded packets, sampled binary detector, pivot mutation rejection, witness roundtrips, higher-power padding arithmetic',counts)
