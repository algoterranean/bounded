from rank_sat import *
from random import Random
rng=Random(3218);total=0;pos=0;neg=0;mutants=0;maxraw=0
# Native actual rank→SAT, target field fixed and all coefficients visible.
fixtures=[
 ((1,1,1),1,(1,),0b11),((2,2,1),1,(1,0,0,1),0b11),
 ((2,2,1),2,(1,0,0,1),0b11),
 ((1,1,1),1,(2,),0b111),((1,1,1),0,(1,),0b111),
 ((1,1,1),0,(0,),0b111),((1,1,1),1,(6,),0b1011)]
for d,k,T,f in fixtures:
 R=Reduction(T,d,k,f);q=1<<R.e
 values=product(range(q),repeat=R.n) if R.n*R.e<=12 else [tuple(rng.randrange(q)for _ in range(R.n))for i in range(64)]
 np=nn=0
 for w in values:
    v=R.up(w);ok=R.cp(w);assert N.raw_verify(R.raw,v)==ok
    if ok:
        assert R.down(v)==tuple(w);np+=1
        # Any single gate-bit mutation cannot satisfy deterministic gate defs.
        vv=list(v);vv[-1]^=1;assert not N.raw_verify(R.raw,vv);mutants+=1
    else:assert R.down(v) is None;nn+=1
    total+=1
 pos+=np;neg+=nn;maxraw=max(maxraw,len(R.raw))
 print('actual CP->raw SAT field',q,'shape',d,'k',k,'vars',R.C.next,'clauses',len(R.C.clauses),'unary raw bits',len(R.raw),'positive/negative CP',np,nn,flush=True)
# Actual SAT→ST in fixed target fields F2/GF4. Choose selector degree
# nondividing e. Both complete source witness transport and actual reverse
# greedy CP extraction. Selected small formulas to pay dense Gaussian.
trans=0;checks=0
for e,f,gen in [(1,0b11,0b111),(2,0b111,0b1011)]:
 mul=S.mulfield(f);q=1<<e;inv=lambda a:next(b for b in range(1,q)if mul(a,b)==1)
 for F in [[],[[]]]:
    raw=N.encode_formula(F);_,D,_=S.build(raw,[gen]);R=S.ST.compile_system(D.eqs)
    assert not any(S.heval([gen],t,mul)==0 for t in range(q))
    sat=not F
    for t in range(q):
        a,ok=S.Q.evaluate(D,[],t,mul);assert ok==sat;checks+=1
        if t==0 and ok:
            w=R.witness(a,mul);assert R.check_witness(w,mul)
            # Real reverse on actual dense ST CP, not promised source bits.
            ext=S.ST.extract_solution(R,w,mul,inv)
            assert all(S.ST.eval_eq(eq,ext,mul)for eq in D.eqs)
            assert N.raw_verify(raw,tuple(ext[i] for i in range(D.n)))
            trans+=1
    print('actual SAT->ST field',q,'raw',len(raw),'shape',R.dim,'k',R.k,'SAT',sat,flush=True)
print('actual CP->raw witness checks',total,'positive',pos,'negative',neg,'gate mutant rejects',mutants,'max unary raw bits',maxraw,'fixed field source checks',checks,'actual reverse ST',trans,flush=True)
