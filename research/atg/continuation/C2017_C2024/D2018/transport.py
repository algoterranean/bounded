"""Guarded actual sparse P and total, explicitly bounded old-Q record transport.
Native microstep execution uses actual serialized rows. Full packet via G2012.
For valid target packets exact trace extraction; malformed marked raw physical NO.
"""
from pathlib import Path
import sys,itertools,random,time
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C2009_C2016/D2010'))
from sparse_pipeline import TallyPipeline,sparse_step,spec,forward,backward,rawparse,width,N,compile_source,YES,NO
sys.path.insert(0,str(here.parents[1]/'C2009_C2016/G2012'))
import outer as Q
P=Q.P
A=12 # 2^10 absorbs conservative 600 quadratic bound plus validation pass

def guard_step(st,a,w):
    tag,*v=st
    def ret(dst,im=1):return dst,tuple(w)+(im,1,1,0)
    if tag=='guard_start':return ret(('guard','out',0,0),2)
    if tag=='guard_rew':return ret(('start',)) if a==0 else ret(st,0)
    if tag=='guard':
        mode,k,s=v
        if a==3:return ret(('guard_rew',)) if mode=='out' and k==0 else ret(NO)
        if a not in(1,2):return ret(NO)
        z=2*s+(a-1);k+=1
        if k<3:return ret(('guard',mode,k,z),2)
        if mode=='out':nxt='in' if z==0 else None
        elif mode=='in':nxt='out' if z==1 else 'first' if z in(2,3) else None
        elif mode=='first':nxt='stroke' if z==4 else None
        else:nxt='stroke' if z==4 else 'in' if z==5 else None
        return ret(('guard',nxt,0,0),2) if nxt is not None else ret(NO)
    return sparse_step(st,a,w)

def guard_raw(F):
    if len(F)%3:return False
    m='out'
    for i in range(0,len(F),3):
        z=4*F[i]+2*F[i+1]+F[i+2]
        if m=='out':m='in' if z==0 else None
        elif m=='in':m='out' if z==1 else 'first' if z in(2,3) else None
        elif m=='first':m='stroke' if z==4 else None
        else:m='stroke' if z==4 else 'in' if z==5 else None
        if m is None:return False
    return m=='out'

def srcsnap(M):return M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,x) for i,x in d.items() if x)) for d in M.tapes),tuple(M.out)
def src_run(code,F):
    q,rows=N.parse(code,2);M=N.Machine(F,2,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);h=[srcsnap(M)]
    # Explicit standard polynomial cap. Never materialize a word of cap bits.
    limit=602*(len(F)+2)**2
    while M.s<q and M.t<limit:M.step();h.append(srcsnap(M))
    if M.s<q or M.t>602*(len(F)+2)**2:return None
    return tuple(M.out),h,M.s==q

def extract(c,F):
    """c was independently validated by exact old Q first. Decode actual paid rows."""
    W=c.trace;t=c.t;q=c.q;n=len(F);p=(q+2)*c.b;out=[]
    for i in range(t+1):
        s=P.unhot(W[p:p+q+2]);p+=q+2
        h=P.unhot(W[p:p+n+2]);p+=n+2
        H=[];C=[]
        for _ in range(5):H.append(P.unhot(W[p:p+t+1]));p+=t+1
        for _ in range(5):
            a=[]
            for j in range(t+1):
                v=P.val(W[p:p+2]);p+=2
                if v:a.append((j,v))
            C.append(tuple(a))
        out.append((s,h,tuple(H),tuple(C)))
    assert p==len(W)-1 and all(None not in x[2] for x in out)
    return out

def bound_replay(C,F,ph,th=None):
    """Total bounded actual wrapper replay on supplied checked list lengths.
    If th is None, demanded physical source-NO branch only."""
    from virtual_wrapper import virtual
    M=N.Machine(F,5,C.q,C.literal_row);rec=[P.snap(M)];pc=[];tc=[];cut=None
    limit=128*(len(F)+2+(len(ph)+2)**2+((len(th)+2)**2 if th else 0))
    while M.s<C.q and M.t<limit:
        st=C.states[M.s]
        if st[0] in ('direct','finish1'):
            out=tuple(M.tapes[0].get(i+1,0)-1 for i in range(2,M.head[0],2))
            ts=tuple(tuple(sorted((i,x) for i,x in z.items() if x)) for z in M.tapes[1:3])
            pc.append((C.sq if st[0]=='finish1' else st[1],M.h,tuple(M.head[1:3]),ts,out))
        if st[0]=='read1':
            if cut is None:
                from virtual_wrapper import packed
                cut=M.t;H,L=packed(M)
                if not(H==[0,0] and L==[{},{}] and all(not any(z.values()) for z in M.tapes[2:])):return None
            tc.append(virtual(M,st[1]))
        rr=C.literal_row(M.s,N.read_input(F,M.h),tuple(z.get(h,0) for z,h in zip(M.tapes,M.head)))
        ex=P.step(rec[-1],rr,F);M.step();ss=P.snap(M)
        if ss!=ex:return None
        rec.append(ss)
    if M.s<C.q:return None
    if th is None:
        if M.s!=C.q+1 or tc:return None
        # NO source final state isn't a target checkpoint, but all preceding P
        # source checkpoints must be exact.
        if pc!=ph[:-1]:return None
    else:
        tc.append(virtual(M,C.eq if M.s==C.q else C.eq+1))
        if tc!=th or pc!=ph:return None
    return rec,cut

def prepare(E,u):
    d=Q.unmark(u)
    if N.parse(E,5) is None or d is None or not d or any(x!=1 for x in d):return None
    S,_,_=compile_source(('guard_start',),guard_step)
    C=TallyPipeline(S,E);wire=C.compile()
    dp=2*(A+2)*(len(d)+1)+12
    return S,C,wire,Q.mark((1,)*dp)

def query_map(S,F,w):
    if Q.unmark(F) is None or not guard_raw(Q.unmark(F)):
        return Q.mark(N.encode_formula((((0,0),),((0,1),),))),bytearray()
    raw=tuple(Q.unmark(F));r=src_run(S,raw)
    if r is None:return None
    K,h,yes=r
    if not yes or rawparse(K)!=spec(rawparse(raw))[0]:return None
    C=rawparse(raw)
    W=Q.unmark(w)
    # Actual submitted challenge propagates only if it verifies.
    wp=Q.mark(forward(C,W)) if Q.val(F,w) else bytearray()
    return Q.mark(K),wp

def transport(S,C,wire,up,E,u,F,w,z):
    """Returns exact old composite Q packet or failure; bounded physical replay.
    Inputs are actual finite explicit bitwords, not a semantic SAT oracle.
    May fail on false target packet or a failed checked simulation invariant."""
    if not all(Q.binary(x) for x in (E,u,F,w,z,wire,up)):return None
    if Q.unmark(F) is None:return bytearray() if Q.qcheck(wire,up,F,w,bytearray()) else None
    raw=tuple(Q.unmark(F));sr=src_run(S,raw)
    if sr is None:return None
    K,ph,syes=sr
    if not guard_raw(raw):
        if syes:return None
        rr=bound_replay(C,raw,ph,None)
        if rr is None:return None
        rec,_=rr;cert=P.build(wire,raw,rec,len(Q.unmark(up)),())
        out=Q.packet(cert)
        return out if Q.qcheck(wire,up,F,w,out) else None
    qr=query_map(S,F,w)
    if qr is None:return None
    fm,wp=qr
    if not syes or tuple(Q.unmark(fm))!=K:return None
    parsed=N.parse(E,5)
    if not Q.qcheck(E,u,fm,wp,z,parsed):return None
    cert=Q.decode(E,fm,u,z,parsed);th=extract(cert,K)
    rr=bound_replay(C,raw,ph,th)
    if rr is None:return None
    rec,cut=rr
    assignment=backward(rawparse(raw),Q.unmark(cert.assignment)) if cert.yes else ()
    out=Q.packet(P.build(wire,raw,rec,len(Q.unmark(up)),assignment))
    return out if Q.qcheck(wire,up,F,w,out) else None

def total_transport(*args):
    # Fixed failure word makes source term total on arbitrary supplied records.
    try:out=transport(*args)
    except (AssertionError,ValueError,IndexError,TypeError):return bytearray()
    return bytearray() if out is None else out

def demo():
    # Actual literal target one-step YES; target packet generated independently.
    q=1;rows=tuple(N.Row(q,(1,2,1,2,1,2,2,0,2,0,2)) for _ in range(972));E=N.serialize(rows,q,5);u=Q.mark((1,))
    S,C,wire,up=prepare(E,u)
    raw=N.encode_formula((((0,1),),));F=Q.mark(raw);w=Q.mark((1,));fm,wp=query_map(S,F,w)
    K=tuple(Q.unmark(fm));T=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(T)];T.step();tr.append(P.snap(T))
    old=Q.packet(P.build(E,K,tr,1,Q.unmark(wp)))
    assert Q.qcheck(E,u,fm,wp,old)
    new=transport(S,C,wire,up,E,u,F,w,old);assert new is not None
    assert Q.qcheck(wire,up,F,w,new)
    print('valid sparse actual full outer Q target bits',len(old),'wrapper bits',len(new),'degree',len(Q.unmark(up)),flush=True)
    # Marked malformed: deterministic real P guard NO, target packet irrelevant.
    for raw in ((0,),tuple((0,0,0,0,1,0,1,0,1,0,0,1))):
        assert not guard_raw(raw)
        F=Q.mark(raw);new=transport(S,C,wire,up,E,u,F,bytearray(),bytearray())
        assert new is not None and Q.qcheck(wire,up,F,bytearray(),new)
        print('malformed marked old Q physical NO bits',len(new),flush=True)
    assert transport(S,C,wire,up,E,u,bytearray(),bytearray(),bytearray())==bytearray() and Q.qcheck(wire,up,bytearray(),bytearray(),bytearray())
    print('unmarked numeric zero Q guard passed')
if __name__=='__main__':demo()
