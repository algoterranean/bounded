"""Actual pinned Q checker and full physical elapsed trace fiber."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from dataclasses import replace
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

@lru_cache(None)
def code(q,yes):
    rows=[]
    for s in range(q):
        dest=s+1 if s+1<q else q+(not yes)
        rows.extend([N.Row(dest,(0,)*5+(1,)+(1,)*5)]*(4*3**5))
    E=N.serialize(rows,q,5)
    return E,N.parse(E,5)

A=[bytearray(),Q.mark(()),Q.mark((0,)),Q.mark((1,)),Q.mark((0,0)),Q.mark((0,1)),Q.mark((1,0)),Q.mark((1,1))]
Fs=[N.encode_formula([]),N.encode_formula([[(0,1)]]),N.encode_formula([[(0,1),(0,0)]]),
    N.encode_formula([[(0,1),(1,1)]]),N.encode_formula([[(0,1)],[(0,0)]]),N.encode_formula([[]]),(1,1)]
cases=baselines=pos=neg=fibers=challenges=0
split_checks=total_but_bad=bad_baseline=correct=bad_certs=0
for q,yes,F in product((1,2,3),(True,False),Fs):
    E,p=code(q,yes);_,rows=p;Fm=Q.mark(F)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    for _ in range(q+1):M.step();H.append(Q.snap(M))
    d=2;u=Q.mark((1,)*d)
    def val(a):return bool(a) and Q.unmark(a) is not None and N.raw_verify(F,Q.unmark(a))
    replies=[]
    for t in (q,q+1):
        for a in A:
            r=replace(Q.build(E,F,H[:q+1],d,()),t=t)
            r=replace(r,assignment=a)
            cases+=1
            test=Q.check_q(E,Fm,u,bytearray(),r,p)
            zero=Q.check_q(E,Fm,u,bytearray(),replace(r,assignment=bytearray()),p)
            baseline=test and (not zero or not a)
            replies.append((t,a,r,baseline))
            if baseline:
                baselines+=1;pos+=bool(a);neg+=not a
    live=[(t,a,r) for t,a,r,b in replies if b]
    bad=[(t,w) for t,a,r in live if not a for w in A if val(w)]
    deferred=any(all(Q.check_q(E,Fm,u,w,r,p) for w in A) for t,a,r in live)
    assert deferred==(bool(live) and not bad)
    split_checks+=1;total_but_bad+=bool(live and bad);bad_baseline+=not live;correct+=deferred;bad_certs+=len(bad)
    for t,a,r,b in replies:
        if not b:continue
        for t2,a2,r2,b2 in replies:
            assert b2==(t2==t and ((not a and not a2) or (bool(a) and val(a2))))
            fibers+=1
        for w in A:
            assert Q.check_q(E,Fm,u,w,r,p)==(bool(a) or not val(w))
            challenges+=1
print("paid historical receipt trials",cases,"canonical baselines",baselines,"YES",pos,"NO",neg,
      "pair fiber comparisons",fibers,"fresh witness challenges",challenges)

print("finite local split checks",split_checks,"baseline total but witnessed false NO",total_but_bad,"no baseline",bad_baseline,"success on all sampled witnesses",correct,"actual false-NO certs",bad_certs)
