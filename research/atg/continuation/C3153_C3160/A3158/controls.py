"""Actual native uniquely faulty table, legal receipt quotient and sharp
fixed-r literal transcript menu bound. No generic SAT solver."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3145_C3152/R3145'))
sys.path.insert(0,str(R/'C3145_C3152/A3150'))
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
from missed_family import Family
from refine import refine,verify_partition
import packed_q as Q
N=Q.N
F=Family(N,3);xs=list(product(range(2),repeat=F.h))
keys=[F.missed(x) for x in xs]
assert len(set(keys))==len(xs)
labels=[(Q.mark(raw),Q.mark((1-x[0],))) for raw,x in zip(keys,xs)]
labels=[(tuple(f),tuple(w)) for f,w in labels]
assert len(set(labels))==len(xs)
# Exact all allowed fault-key actions and actual candidate Q outcomes.
# Include INVALID Q as observed terminal outcome, not as a legal Q proof.
O={};E={};receipts={};maxelapsed=0;passes=bad=checks=0
for i,x in enumerate(xs):
    F.choose(x)
    assert tuple(F.E[p] for p in F.pos)==x
    h=('live',i);O[h]=('live',);E[h]=[]
    for j,y in enumerate(xs):
        raw=keys[j];w=(1-y[0],)
        assert N.raw_verify(raw,w)
        sign,t,H=F.run(raw,Q);maxelapsed=max(maxelapsed,t)
        z=Q.build(F.E,raw,H,10,F.legal[raw] if sign else None)
        ok=Q.check_q(F.E,Q.mark(raw),Q.mark([1]*10),Q.mark(w),z,(F.q,F.rows))
        assert ok==(i!=j) and sign==ok
        checks+=1;passes+=int(ok);bad+=int(not ok)
        t=('leaf',i,j);O[t]=('done',ok);E[t]=[]
        E[h].append((labels[j],t))
        receipts[i,j]=(ok,sign)
q,qo,qe,lifts,rounds=refine(O,E)
live=[('live',i) for i in range(len(xs))]
assert len({q[h] for h in live})==len(xs)
assert len(qo)==len(xs)+2 and verify_partition(O,E,q)
# Every-fiber physical lift for all query keys is already checked Q above.
# Verify exact correspondence with stored actual post-check status.
for (h,a,c),t in lifts.items():
    assert h[0]=='live' and t[0]=='leaf' and t[1]==h[1]
    j=labels.index(a);assert t[2]==j and qo[c]==('done',receipts[h[1],j][0])
# A one-bit low state label loses the unique diagonal fault distinction.
assert not verify_partition(O,E,{h:('live',h[1]%2) if h in live else O[h] for h in O})
print('actual unique-fault full actions',len(xs),'states',F.q,'dense bits',len(F.E),
      'literal Q checks',checks,'passed',passes,'invalid',bad,'max elapsed',maxelapsed,
      'refinement',rounds,'initial classes',len({q[h] for h in live}),'actual lift edges',len(lifts),flush=True)
# Sharp fixed-r source: consecutive groups of r literal target keys.
# Complete candidate replay is allowed to continue after invalid NO.
# No prior-Q-status tests in this special teacher, final mismatch status only.
# All earlier physical Q checks above are reused for the exact same fixed code,
# formula, challenge and actual one-round record. There is NO changed packet.
for r in range(1,5):
    V={};A={};Vstatus={};initial=[];rtotal=0;literalmenu=set()
    for i in range(len(xs)):
        lo=r*(i//r);group=list(range(lo,min(lo+r,len(xs))))
        schedule=group+[group[-1]]*(r-len(group))
        assert i in schedule
        st=('round',i,0);initial.append(st)
        failed=False;last=None
        for j in range(r+1):
            h=('round',i,j)
            V[h]=('terminal',failed) if j==r else ('live',j)
            Vstatus[h]=(V[h],last)
            A[h]=[]
            if j==r:
                assert failed;continue
            k=schedule[j];literalmenu.add(labels[k])
            ok,_=receipts[i,k]
            A[h]=[(labels[k],('round',i,j+1))]
            failed|=not ok;last=ok;rtotal+=1
    zz,zobs,ze,zlift,rr=refine(V,A)
    ss,_,_,_,_=refine(Vstatus,A)
    c=len({zz[h] for h in initial});cfull=len({ss[h] for h in initial})
    assert c==(len(xs)+r-1)//r and cfull==len(xs)
    assert len(literalmenu)==len(xs)
    assert verify_partition(V,A,zz) and verify_partition(Vstatus,A,ss)
    for (h,a,t),g in zlift.items():
        assert g[1]==h[1] and g[2]==h[2]+1
        assert (h[1],labels.index(a)) in receipts
    print('r',r,'terminal-only classes',c,'chronological-Q-status classes',cfull,
          'literal menu',len(literalmenu),'actual path receipt references',rtotal,
          'verified every-fiber edge table',len(zlift),'rounds',rr)
