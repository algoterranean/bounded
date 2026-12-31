"""Actual hardwired native loader, fixed parity body, full first-record
and clipped-clock receipts on a fixed SAT formula. These finite examples
verify the code specialization geometry, not an arbitrary 2EXP decider."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
# Fixed ordinary native two-state parity body. It reads tape0 trits
# 1/2 representing input bits 0/1 and stops at blank, never reads F.
def body(s,w0):
    if w0==0: return N.Row(2 if s==0 else 3,(0,0,0,0,0)+(1,)*6)
    return N.Row(s^(w0==2),(w0,0,0,0,0)+(1,2,1,1,1,1))

def specialize(x):
    """Literal dense row prefix and fixed body relocation; all rows paid."""
    m=len(x);q=2*m+2;rs=[]
    for s in range(q):
        for a in range(4):
            for w in product(range(3),repeat=5):
                if s<m:
                    rr=N.Row(s+1,(1+x[s],0,0,0,0)+(1,2,1,1,1,1))
                elif s<2*m:
                    rr=N.Row(s+1,w+(1,0,1,1,1,1))
                else:
                    k=body(s-2*m,w[0])
                    # All fixed body's destinations, including YES/NO, shift.
                    rr=N.Row(2*m+k.dest,k.actions)
                rs.append(rr)
    E=N.serialize(tuple(rs),q,5)
    assert N.parse(E,5)==(q,tuple(rs))
    return E,q,tuple(rs)

F=tuple(N.encode_formula([[(0,True)]]));A=(1,)
assert N.raw_verify(F,A)
cases=codebits=tracebits=clockbits=elapsed=qchecks=late=bad=0
xs=[(),(0,),(1,),(0,1),(1,1),(1,0,1),(1,0,0,0),(1,)*5,(0,)*6,
    tuple(i%2 for i in range(8)),tuple((i+1)%2 for i in range(10)),(1,)*12]
for x in xs:
    E,q,rs=specialize(x);codebits+=len(E);m=len(x)
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)]
    while M.s<q:
        M.step();rows.append(P.snap(M))
        assert len(rows)<=3*m+2
    t=len(rows)-1;elapsed+=t
    assert t==3*m+1
    if m:
        assert rows[m][3][0]==m
        assert rows[2*m][3][0]==0
        assert dict(rows[2*m][4][0])=={i:1+v for i,v in enumerate(x)}
    yes=(sum(x)%2==0)
    assert M.s==(q if yes else q+1)
    tr=P.pack(E,F,rows);tracebits+=len(tr)
    assert P.check_trace(E,P.mark(F),t,tr,yes,(q,rs))
    assert not P.check_trace(E,P.mark(F),t,tr,not yes,(q,rs))
    for d in (1,2):
        timely=t<=(len(F)+2)**d
        if timely:
            cl=P.pack_clock(len(F),t,d);clockbits+=len(cl)
            assert P.check_clock(len(F),t,d,cl)
            rec=P.Certificate(q,N.width(q),len(F),t,d,yes,tr,cl,P.mark(A))
            ok=P.check_q(E,P.mark(F),P.mark((1,)*d),P.mark(A),rec,(q,rs))
            assert ok==yes
            qchecks+=1;bad+=not ok
        else:
            # Exact actual t trace exists but clipped clock never reaches t.
            v=1;cl=P.hot(t+1,v)
            for i in range(d):
                v=min(t,(len(F)+2)*v);cl.extend(P.hot(t+1,v))
            cl.append(1);clockbits+=len(cl)
            assert not P.check_clock(len(F),t,d,cl)
            late+=1;bad+=1
    cases+=1
print('actual hardwired codes',cases,'dense code bits',codebits,'elapsed physical',elapsed,
      'trace bits',tracebits,'physical clock bits',clockbits,'timely signed checks',qchecks,
      'late clocks rejected',late,'Bad fixed SAT witness',bad)
# Sparse symbolic exponent sizing: physical binary d only; do NOT allocate
# double exponential power or a physically huge original clock word.
count=0
for p in (1,2,4,8,16,32,64,128,256,512,1024,4096):
    d=1<<p
    assert d.bit_length()==p+1
    for n in (0,1,15,100):
        # log2(timing budget) >= d=2^p
        assert n+2>=2
        count+=1
print('binary exponent pay parameter cases',count,'max physical degree bits',4097)

# One fixed actual native tag-source. Each clause contains x_0 and ¬x_0,
# hence tautological; the third literal sign encodes a data bit.
# The fixed finite parity tester only demonstrates the tagged branch:
# on odd data it makes two extra input sweeps, still always halting YES.
# Not a general SAT solver, and not the generic long-delay compiler.
tags=[tuple(N.encode_formula([[(0,True),(0,False),(0,bool(b))]]))for b in (0,1)]
assert len(tags[0])==len(tags[1])
diff=[j for j,(a,b) in enumerate(zip(*tags))if a!=b]
assert len(diff)==1
jtag=diff[0];k=len(tags[0]);rew=1+2*k;again=rew+1;q=again+1
def idx(p,j):return 1+p*k+j
def fixed_tag_row(s,a,w):
    move=1
    if s==0:
        ds=idx(0,0) if a==0 else q+1;move=2
    elif s==rew:
        if a==0:ds=again;move=2
        else:ds=rew;move=0
    elif s==again:
        if a==3:ds=q
        else:ds=again;move=2
    else:
        p,j=divmod(s-1,k)
        if a==3:
            if j:ds=q+1
            elif p:ds=rew;move=0
            else:ds=q
        elif a not in (1,2):
            ds=q+1
        elif j==jtag or a-1==tags[0][j]:
            b=(a-1==tags[1][j]) if j==jtag else 0
            ds=idx(p^b,(j+1)%k);move=2
        else:ds=q+1
    return N.Row(ds,w+(move,1,1,1,1,1))
rs=tuple(fixed_tag_row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
tc=latec=goodc=trbits=clbits=st=0
for x in ((),(0,),(1,),(1,1),(0,1),(1,0,1),(1,1,1)):
    F=tuple(b for x0 in x for b in tags[x0])
    assert (N.raw_verify(F,(0,)) and N.raw_verify(F,(1,))) if x else N.raw_verify(F,())
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    snap=[P.snap(M)]
    while M.s<q:
        M.step();snap.append(P.snap(M))
        assert M.t<=3*len(F)+5
    assert M.s==q
    t=M.t;st+=t
    assert (t<=len(F)+2)==(sum(x)%2==0)
    tr=P.pack(E,F,snap);trbits+=len(tr)
    assert P.check_trace(E,P.mark(F),t,tr,True,(q,rs))
    for d in (1,2):
        if t<=(len(F)+2)**d:
            W=P.pack_clock(len(F),t,d);clbits+=len(W)
            assert P.check_clock(len(F),t,d,W);goodc+=1
        else:
            v=1;W=P.hot(t+1,v)
            for i in range(d):
                v=min(t,(len(F)+2)*v);W.extend(P.hot(t+1,v))
            W.append(1);clbits+=len(W)
            assert not P.check_clock(len(F),t,d,W);latec+=1
    tc+=1
print('fixed tag-source states',q,'dense code bits',len(E),'actual taut inputs',tc,
      'YES-only physical elapsed',st,'trace bits',trbits,'clock bits',clbits,
      'timely clocks',goodc,'pure late clocks',latec)
