"""Actual exponential record counter and proof-view symbolic terminal guard."""
from pathlib import Path
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("counter1665",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
N,enc,mark,verify=Q.N,Q.enc,Q.mark,Q.verify
def compile_counter(k):
    assert k>=1
    rewind,add,q=k+1,k+2,k+3
    def row(s,a,w):
        x=w[0]
        # all actions exact native rows, preserve other tapes
        def R(dst,b,move):return N.Row(dst,(b,)+w[1:]+(1,)+(move,)+(1,)*4)
        if s==0:return R(1,0,2)
        if 1<=s<=k:return R(s+1 if s<k else rewind,1,2 if s<k else 0)
        if s==rewind:return R(add if x==0 else rewind,x,2 if x==0 else 0)
        if s==add:
            if x==0:return R(q,0,1)
            if x==1:return R(rewind,2,0)
            return R(add,1,2)
        raise AssertionError
    from itertools import product
    rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
    E=N.serialize(rows,q,5)
    assert N.parse(E,5)==(q,rows)
    return E,rows,q
def checked_total_code(k,E,d):
    # fixed structural proof template, exact full row equality;
    # its semantic invariant proven in NOTE, not by running 2^k steps.
    if k<1 or d<k+3:return False
    expected,_,_=compile_counter(k)
    return E==expected
def time_formula(k):return 4*(1<<k)+k-2
def run(E,rows,q,F,k):
    M=N.Machine(F[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    assert M.run(1<<(k+3))==q
    assert M.t==time_formula(k)
    return M.t
# Fixed recognized source: first query T_k, invalid challenge; source
# observes only separate witness bit0 (actual sign known YES structurally).
# Terminal K_b both genuine contradictions; no record fields observed.
def T(k):return enc(tuple(((i,0),(i,1)) for i in range(k)))
K0=enc(((),));K1=enc((((0,1),),((0,0),)))
def guard_certificate(k,E,d,F,a):
    if not checked_total_code(k,E,d):return False
    G=T(k)
    if not verify(G,a) or verify(G,()):return False
    raw=K1 if a[0] else K0
    return F==raw and not verify(F,())
# Certificate does not execute native records. Verify both possible
# terminal branches; actual YES establishes first separate field validity.
runs=0;certs=0;rowsizes=[];maxsteps=0
for k in (1,2,4,8,12):
    E,rows,q=compile_counter(k);d=k+3
    rowsizes.append((k,len(E),time_formula(k)))
    for b in (0,1):
        a=mark((b,)+(0,)*(k-1));F=K1 if b else K0
        assert guard_certificate(k,E,d,F,a);certs+=1
        assert not guard_certificate(k,E,d,K0 if b else K1,a)
        assert not guard_certificate(k,E,d,F,a[:-1])
        assert not guard_certificate(k,E,d-1,F,a)
        maxsteps=max(maxsteps,run(E,rows,q,T(k),k))
        run(E,rows,q,F,k);runs+=2
    assert not guard_certificate(k,E[:-1]+(0,),d,K0,mark((0,)*k))
print(dict(code_and_elapsed=rowsizes,actual_native_runs=runs,
           accepted_symbolic_certificates=certs,rejected_variants=35,
           max_native_steps=maxsteps))
