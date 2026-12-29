"""Actual same-outer-code safe κ retraction, physical equality and
receipt branch, raw fallback, and supplied target record transport.
policy 'even' intentionally partial receipt, 'all' honest on legal raws.
No host parser/normalizer used by emitted native machine."""
from pathlib import Path
import sys,hashlib
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2153_C2160/G2156'))
from record_transfer import *
class SafePipeline(CanonPipeline):
    def __init__(self,P,pq,E,policy='even'):
        super().__init__(P,pq,E)
        assert policy in ('even','all');self.policy=policy
    def row(self,st,a,w):
        tag,*v=st;wr=list(w);ms=[1]*5
        def ret(nxt,wr0=None,m0=1,im=1):
            if wr0 is not None:wr[0]=wr0
            ms[0]=m0
            return nxt,tuple(wr)+(im,*ms)
        # κ has successfully produced complete paired candidate and its
        # right wall; old can_irew returns to physical pair origin.
        if tag=='can_irew' and w[0]==2:return ret(('safe_irew',))
        if tag=='safe_irew':
            return ret(('safe_begin',)) if a==0 else ret(st,im=0)
        if tag=='safe_begin':
            # left pair 2,1 and raw left wall; move both to first bit.
            return ret(mvstate(0,1,2,('safe_pair',True,0)),m0=2,im=2)
        if tag=='safe_pair':
            same,par=v
            if w[0]==1:
                if a in (1,2):return ret(('safe_second',same,par^1,a),m0=2)
                if a==3:return ret(('safe_second',False,par,a),m0=2)
                return ret(NO)
            if w[0]!=2:return ret(NO)
            if a in (1,2):return ret(('safe_pair',False,par^1),im=2)
            if a!=3:return ret(NO)
            ok=self.policy=='all' or par==0
            return ret(('safe_select',same,ok))
        if tag=='safe_second':
            same,par,old=v
            if w[0] not in (1,2):return ret(NO)
            return ret(('safe_pair',same and old==w[0],par),m0=2,im=2 if old!=3 else 1)
        if tag=='safe_select':
            same,ok=v
            # Fixed candidate: no changed map even if receipt true.
            # Changed accepted: keep K; changed rejected: erase and
            # physically stream original raw into the same paired tape.
            nxt=('safe_rew',same or ok)
            return ret(mvstate(0,2,0,nxt))
        if tag=='safe_rew':
            keep=v[0]
            if w[0]==2:
                return ret(('can_clear_r',1) if keep else ('safe_erase_begin',))
            return ret(mvstate(0,2,0,st)) if w[0]==1 else ret(NO)
        if tag=='safe_erase_begin':
            # retain marker2 at origin while clearing entire candidate
            return ret(('safe_erase',),m0=2) if w[0]==2 else ret(NO)
        if tag=='safe_erase':
            if w[0]==0:return ret(('safe_erase_back',),m0=0)
            return ret(st,wr0=0,m0=2)
        if tag=='safe_erase_back':
            if w[0]==2:return ret(('safe_raw_irew',),m0=2)
            return ret(st,m0=0) if w[0]==0 else ret(NO)
        if tag=='safe_raw_irew':
            if a==0:return ret(('safe_raw_copy',),wr0=1,m0=2,im=2)
            return ret(st,im=0)
        if tag=='safe_raw_copy':
            if a in (1,2):return ret(('safe_raw_copy2',a),wr0=1,m0=2)
            if a==3:return ret(('safe_raw_seal2',),wr0=2,m0=2)
            return ret(NO)
        if tag=='safe_raw_copy2':
            return ret(('safe_raw_copy',),wr0=v[0],m0=2,im=2)
        if tag=='safe_raw_seal2':
            return ret(mvstate(0,3,0,('safe_rew',True)),wr0=2)
        return super().row(st,a,w)

def paired(F):return (2,1)+tuple(v for b in F for v in (1,b+1))+(2,2)
def read_wire(M,K):
    t=M.tapes[0]
    assert tuple(t.get(i,0) for i in range(2*len(K)+4))==paired(K)
    assert all(not v for i,v in t.items() if i>=2*len(K)+4)
    assert M.head[0]==0

def safe_spec(Cn,policy='even'):
    raw=N.encode_formula(Cn);K,names=spec(Cn)
    same=raw==K;ok=policy=='all' or len(raw)%2==0
    changed=not same and ok
    return raw,K if changed else raw,names,changed,(same,ok)

def transfer_safe(C,F,K,rec,old_challenge,new_challenge,lift,dp,branch,keep_full=True):
    assert Q.check_q(C._targetE,Q.mark(K),Q.mark((1,)*rec.d),old_challenge,rec)
    checkpoints=decode_trace(C._targetE,K,rec)
    M=N.Machine(F,5,C.q,C.literal_row)
    hist=[Q.snap(M)] if keep_full else None
    count=0;cut=None;seen=[];erases=0
    while M.s<C.q:
        st=C.states[M.s]
        if st[0]=='safe_select':seen.append(st[1:])
        if st[0]=='safe_erase':erases+=1
        if st[0]=='read1':
            if cut is None:cut=M.t;read_wire(M,K)
            assert virtual(M,st[1])==checkpoints[count]
            count+=1
        r=C.literal_row(M.s,N.read_input(F,M.h),tuple(t.get(j,0) for t,j in zip(M.tapes,M.head)))
        if hist is not None:expected=Q.step(hist[-1],r,F)
        M.step()
        if hist is not None:
            actual=Q.snap(M);assert expected==actual;hist.append(actual)
        assert M.t<10000000
    assert seen==[branch] and cut is not None
    assert count==len(checkpoints)-1 and (M.s==C.q)==rec.yes
    assert virtual(M,C.eq if rec.yes else C.eq+1)==checkpoints[-1]
    assert (erases>0)==(branch==(False,False))
    # same old candidate e,d chooses same d' before raw input.
    witness=lift(rec.assignment[:-1]) if rec.yes else None
    if rec.yes:assert N.raw_verify(F,witness)
    if hist is not None:
        new=Q.build(C.E,F,hist,dp,witness)
        assert Q.check_q(C.E,Q.mark(F),Q.mark((1,)*dp),new_challenge,new)
        assert len(new.assignment)==len(witness)+1
        return M.t,cut,erases,new
    return M.t,cut,erases,None

if __name__=='__main__':
    P,pq=compile_actual()
    q=1;rr=tuple(N.Row(q,(0,0,0,0,0,1,1,1,1,1,1)) for _ in range(972));E=N.serialize(rr,q,5)
    C=SafePipeline(P,pq,E,'even');wire=C.compile();C._targetE=E
    print('same literal safe wrapper',C.q,len(wire),hashlib.sha256(wire).hexdigest(),flush=True)
    # One target e and one old d. New d' chosen BEFORE any F.
    d=1;dp=22
    for Cn in ((),(((0,1),),),(((1,1),),),(((2,1),),)):
        F,K,names,changed,branch=safe_spec(Cn)
        T=N.Machine(K,5,q,lambda s,a,w:rr[N.scan_index(s,a,w)])
        oldhist=[Q.snap(T)];T.step();oldhist.append(Q.snap(T))
        width=1+max((i for c in Cn for i,b in c),default=-1)
        v=(1,)*(len(names) if changed else width)
        assert N.raw_verify(K,v)
        rec=Q.build(E,K,oldhist,d,v)
        def lift(a):
            if not changed:return tuple(a)
            w=[0]*width
            for i,b in zip(names,a):w[i]=b
            return tuple(w)
        elapsed,cut,erases,new=transfer_safe(C,F,K,rec,bytearray(),bytearray(),lift,dp,branch)
        print('actual same-wrapper Q',len(F),len(K),'branch equality/receipt',branch,'changed',changed,'elapsed',elapsed,'cut',cut,'erase rows',erases,'old/new degree',d,dp,'trace bits',len(rec.trace),len(new.trace),'clock',len(new.clock),'assignment',tuple(new.assignment[:-1]),flush=True)
    # Actual malformed raw direct NO and original Q accepted, even
    # though the fixed toy target is always YES on legal examples.
    F=(0,);M=N.Machine(F,5,C.q,C.literal_row);hist=[Q.snap(M)]
    while M.s<C.q:M.step();hist.append(Q.snap(M))
    assert M.s==C.q+1
    new=Q.build(wire,F,hist,dp,None)
    assert Q.check_q(wire,Q.mark(F),Q.mark((1,)*dp),bytearray(),new)
    print('same-wrapper malformed direct NO',len(F),M.t,'degree',dp,'trace',len(new.trace),flush=True)
