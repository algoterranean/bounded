from rigidity import *
for cls in [[],[[(0,True)]]]:
    raw=tuple(N.encode_formula(cls))
    n0,D=U.dag(raw);R=ST.compile_system(D.eqs)
    oldT,oldCP,cell=U.almost_witness(R,D.evaluate([0]*D.n,0,U.mul2))
    s4,ok=U.Q.evaluate(D,[0]*D.n,2,U.mul4);assert ok
    shp,ct,ax=P.eq_core(R.dim[0],R.dim[2])
    A0=P.pad(oldT,R.dim,oldCP,shp,ct,ax)
    P0=P.pad(R.T,R.dim,P.unpack(R.witness(s4,U.mul4),R.dim),shp,ct,ax)
    shp,ct,ax=P.diag_core(max(1,R.k-R.dim[0]-P0.d[0]))
    A1=P.pad(A0.T,A0.d,A0.terms,shp,ct,ax)
    P1=P.pad(P0.T,P0.d,P0.terms,shp,ct,ax)
    assert P.check(A1.T,A1.d,A1.terms,U.mul2)
    assert P.check(P1.T,P1.d,P1.terms,U.mul4)
    mut=bytearray(P1.T);n=P1.d[0];mut[(cell*n+cell)*n+R.dim[2]-1]^=1
    assert mut==A1.T
    old=A1.terms;data=(n0,D,R,P0,P1,None)
    bits=tuple([1]*n0)
    w=U.lift(raw,bits,data)
    assert W.unmark(w) is not None
    terms=P.unpack(W.unmark(w),P1.d)
    result=audit(raw,data,terms,old)
    print('literal',len(raw),'n',P1.d[0],'k',len(terms),'d',len(R.matrices),'canonical',result,flush=True)
    new,ev=mix(terms,R.dim[0],R.dim[2],len(R.matrices))
    assert set(new)!=set(terms)
    result=audit(raw,data,new,old)
    print('mixed CP',ev,'result',result,flush=True)
print('four actual minimal CP audits, two mixed witnesses',flush=True)
