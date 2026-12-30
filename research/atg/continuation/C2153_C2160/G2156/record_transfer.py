"""Actual supplied-record-driven standard FP construction for the G2148
canonical wrapper (target history not independently rerun)."""
from pathlib import Path
import sys,hashlib,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2145_C2152/G2148'))
from wrapper import *
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
# Historical literal old-Q decode: copy actual rows, then replay wrapper
# up to those exact target checkpoints against supplied paid record.
def decode_trace(E,F,rec):
    q=rec.q;n=len(F);T=rec.t;W=rec.trace;p=(q+2)*rec.b
    rows=[]
    def take(k):
        nonlocal p
        z=W[p:p+k];p+=k
        return z
    for t in range(T+1):
        s=Q.unhot(take(q+2));h=Q.unhot(take(n+2))
        H=tuple(Q.unhot(take(T+1)) for _ in range(5));C=[]
        for _ in range(5):
            tr=[]
            for j in range(T+1):
                v=Q.val(take(2))
                if v:tr.append((j,v))
            C.append(tuple(tr))
        rows.append((s,h,H,tuple(C)))
    assert p==len(W)-1
    return tuple(rows)

def static_map(C,P,pq):
    # Independently recompute the exact rotated-row map from SOURCE
    # literal rows and compare wrapper literal rows; no compiler row()
    # used for comparison. For all five scanned trits and all input trits.
    pre=decode_native(P,pq);n=0;mid=0;outstatic=0
    for s in range(pq):
      for a in range(4):
        for w4 in itertools.product(range(3),repeat=4):
          # All source rows for 3 possible unused output symbols.
          rr=[pre(s,a,w4+(v,)) for v in range(3)]
          sig=[(r.dest,r.actions[:4],r.actions[5:]) for r in rr]
          assert sig[0]==sig[1]==sig[2]
          for v,r in enumerate(rr):
            ac=r.actions
            assert (ac[10]==1 and ac[4]==v) or (ac[10]==2 and ac[4] in (1,2))
            if ac[10]==2:assert ac[4]==rr[0].actions[4]
            outstatic+=1
            d= C.q+1 if r.dest==pq+1 else C.idx[('can_seal1',)] if r.dest==pq else C.idx[('can_pre',r.dest)]
            route=NO if d==C.q+1 else C.states[d]
            dest=C.idx[('can_out2',ac[4],route)] if ac[10]==2 else d
            actions=(1 if ac[10]==2 else v,)+ac[:4]+(ac[5],2 if ac[10]==2 else 1)+ac[6:10]
            literal=C.literal_row(C.idx[('can_pre',s)],a,(v,)+w4)
            assert (literal.dest,literal.actions)==(dest,actions)
            n+=1
    for st in C.states:
      if st[0]!='can_out2':continue
      _,v,nxt=st;dest=C.q+1 if nxt==NO else C.q if nxt==YES else C.idx[nxt]
      for a,w in SCANS:
        literal=C.literal_row(C.idx[st],a,w)
        assert (literal.dest,literal.actions)==(dest,(v,)+w[1:]+(1,2,1,1,1,1))
        mid+=1
    return n,mid,outstatic

def transfer(C,parsed,F,K,rec,old_challenge,new_challenge,lift,j,L,c):
    # Both caller-provided old packed target packet and κ equality are
    # checked. The target table is already compiled into C.
    assert Q.check_q(C._targetE,Q.mark(K),Q.mark((1,)*rec.d),old_challenge,rec)
    checkpoints=decode_trace(C._targetE,K,rec)
    M=N.Machine(F,5,C.q,C.literal_row);hist=[Q.snap(M)];count=0;cut=None
    # Counted upper fence from paid source j, explicit target elapsed and
    # independently measured fixed compiler polynomial. Use ordinary
    # native execution but never search beyond polynomial paid budget.
    Smax=c*(500*(len(F)+2)**3+rec.t+len(F)+L)**c
    # Actual polynomial in explicit input/target trace/code for fixed c.
    while M.s<C.q:
        st=C.states[M.s]
        if st[0]=='read1':
            if cut is None:
                cut=M.t;t=M.tapes[0]
                assert tuple(t.get(k,0) for k in range(2*len(K)+4))==(2,1)+tuple(v for b in K for v in (1,1+b))+(2,2)
                assert M.head[0]==0
            assert count<len(checkpoints)-1
            assert virtual(M,st[1])==checkpoints[count]
            count+=1
        rr=C.literal_row(M.s,N.read_input(F,M.h),tuple(z.get(h,0) for z,h in zip(M.tapes,M.head)))
        expected=Q.step(hist[-1],rr,F)
        M.step();actual=Q.snap(M);assert actual==expected;hist.append(actual)
        assert M.t<=Smax
    assert count==len(checkpoints)-1 and cut is not None
    q=C.eq
    assert virtual(M,q if M.s==C.q else q+1)==checkpoints[-1]
    assert (M.s==C.q)==rec.yes
    witness=lift(rec.assignment[:-1]) if rec.yes else None
    if rec.yes:assert N.raw_verify(F,witness)
    else:assert Q.unmark(new_challenge) is None or not N.raw_verify(F,Q.unmark(new_challenge))
    # Measured chosen degree: a paid unary sufficient value no power
    # expansion. Root's general clock transfer additionally can use
    # code budget and proven C; this fixture uses a small exact horizon.
    dp=1;v=min(M.t,len(F)+2)
    while v<M.t:dp+=1;v=min(M.t,v*(len(F)+2))
    new=Q.build(C.E,F,hist,dp,witness)
    assert Q.check_q(C.E,Q.mark(F),Q.mark((1,)*dp),new_challenge,new,parsed=parsed)
    return new,cut,count

if __name__=='__main__':
 P,pq=compile_actual()
 # Correct YES on tiny supplied canonical K=empty, nonempty taut raw.
 q=1;rr=tuple(N.Row(q,(0,0,0,0,0,1,1,1,1,1,1)) for _ in range(972));E=N.serialize(rr,q,5)
 C=CanonPipeline(P,pq,E);wire=C.compile();C._targetE=E
 print('literal wrapper states',C.q,'bits',len(wire),'SHA256',hashlib.sha256(wire).hexdigest(),flush=True)
 print('static actual row-map counts pre,out2,source-output',static_map(C,P,pq),flush=True)
 parsed=N.parse(wire,5);assert parsed is not None
 for Cn in ((),(((0,0),(0,1)),)):
    F=N.encode_formula(Cn);K,names=spec(Cn);assert K==()
    # Supplied genuine target history/clock/YES witness once.
    T=N.Machine(K,5,q,lambda s,a,w:rr[N.scan_index(s,a,w)])
    oldhist=[Q.snap(T)];T.step();oldhist.append(Q.snap(T))
    rec=Q.build(E,K,oldhist,1,())
    Pbody,presteps=run(P,pq,F);assert Pbody==K
    width=1+max((v for c in Cn for v,b in c),default=-1)
    def lift(a):
      w=[0]*width
      for k,b in zip(names,a):w[k]=b
      return tuple(w)
    new,cut,count=transfer(C,parsed,F,K,rec,bytearray(),bytearray(),lift,5,len(E),3)
    print('supplied old YES→new YES full Q','F/K',len(F),len(K),'standalone pre',presteps,'cut',cut,'old elapsed',rec.t,'new elapsed',new.t,'checkpoints',count+1,'old/new degree',rec.d,new.d,'old/new trace',len(rec.trace),len(new.trace),'witness',tuple(new.assignment[:-1]),'clock',len(new.clock),flush=True)
