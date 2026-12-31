"""Actual marked Val, physical firstRecord and clipped clock in a finite
adaptive teacher fixture. Fixed scan-to-YES toy code NOT full O."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
# Scan the actual raw input once and halt YES. This toy machine is used
# only with independently Val-verified formulas; not a global SAT solver.
E=N.serialize([N.Row(1 if a==3 else 0,tuple(w)+(2,)+(1,)*5)
               for a in range(4) for w in product(range(3),repeat=5)],1,5)
P=N.parse(E,5);assert P is not None
def physical(F):
    q,table=P
    M=N.Machine(F,5,q,lambda s,a,w:table[N.scan_index(s,a,w)])
    rows=[Q.snap(M)]
    while M.s<q:
        M.step();rows.append(Q.snap(M))
    assert M.s==q and M.t==len(F)+2
    return rows
def candidate(d,i,prefix):
    # Later candidates depend on previous *physical* packed reply bits.
    # Force no dependence on exponential-horizon padding.
    z=sum(sum(h.trace[j]for j in range(0,len(h.trace),max(1,len(h.trace)//13)))+
          sum(h.clock[j]for j in range(0,len(h.clock),max(1,len(h.clock)//7)))
          for h in prefix if h is not None)
    bit=(d+i+z)&1
    # actual two unit clauses on the same variable, positive or UNSAT.
    C=[[(0,bit)],[(0,bit if i%3!=1 else 1-bit)]]
    w=(bit if i%3!=2 else 1-bit,)
    return tuple(N.encode_formula(C)),w
valid=invalid=wrong=clockbits=tracebits=adaptive=0
for d in (1,2,3,5,12,32,64,128,256):
    pre=[]
    for i in range(7):
        F,w=candidate(d,i,pre)
        if i:
            # Recompute candidate on empty history and count actual adaptivity.
            adaptive+=int((F,w)!=candidate(d,i,[]))
        ok=N.raw_verify(F,w)
        if not ok:
            invalid+=1
            pre.append(None)
            continue
        rows=physical(F);t=len(rows)-1
        # Actual firstRecord physical receipt independent of giant horizon.
        rec=Q.build(E,F,rows,d,w)
        assert len(rec.clock)==(d+1)*(t+1)+1
        assert len(rec.trace)==Q.shape(1,len(F),t)
        assert t<=(len(F)+2)**d
        fm,um,wm=Q.mark(F),Q.mark((1,)*d),Q.mark(w)
        assert Q.check_q(E,fm,um,wm,rec,P)
        # Reject corrupt clock/trace and wrong valuation.
        rec.clock.pop();assert not Q.check_q(E,fm,um,wm,rec,P);rec.clock.append(1)
        rec.trace.pop();assert not Q.check_q(E,fm,um,wm,rec,P);rec.trace.append(1)
        orig=rec.assignment;rec.assignment=Q.mark((1-w[0],))
        assert not Q.check_q(E,fm,um,wm,rec,P);rec.assignment=orig
        wrong+=3;valid+=1;clockbits+=len(rec.clock);tracebits+=len(rec.trace)
        pre.append(rec)
    # Every matrix Val(F,w) AND no timely checked receipt fails.
    for i,r in enumerate(pre):
        F,w=candidate(d,i,pre[:i])
        assert (not N.raw_verify(F,w)) if r is None else Q.check_q(E,Q.mark(F),Q.mark((1,)*d),Q.mark(w),r,P)
    print('native adaptive reply fixture degree',d,'rounds',len(pre),'valid',sum(r is not None for r in pre),
          'clipped clock max',max(len(r.clock)for r in pre if r is not None))
print('new native firstRecord/clock/Val checks accepted',valid,'invalid-Val dummy',invalid,'corrupt rejects',wrong,
      'actual history-derived candidate changes',adaptive,'clock bits',clockbits,'trace bits',tracebits,'code bits',len(E))
# Independently exercise explicit elementary cutoff via log2 argument.
growth=0
for k in range(11):
    K=2**(2*k+4)
    for d in (K,K+1,K+7,2*K-1,2*K,3*K+3):
        m=d.bit_length()-1
        assert 2*k+4<=m and (d+2)**k<=2**d
        growth+=1
print('explicit polynomial dominance checks',growth)

def economical_cap(n,t,d):
    """Binary numeric degree and elapsed; no unary degree/time horizon."""
    if d<1 or t<1:return False,0
    v=min(t,1);j=0
    while j<d and v<t:
        v=min(t,(n+2)*v);j+=1
    assert j<=t.bit_length()
    return v==t,j
ct=0;large=0
for n,t,d in product(range(0,9),range(1,100),range(1,20)):
    ok,j=economical_cap(n,t,d)
    assert ok==(t<=(n+2)**d)
    ct+=1
for bits in (10,20,100,1000,10000):
    # Binary d huge; never constructs unary d or the exponentiation.
    d=(1<<bits)+3
    ok,j=economical_cap(3,100003,d)
    assert ok and j<=17;large+=1
print('economical binary-degree clock comparisons',ct,'huge-degree capped comparisons',large)
