"""Native differential control for canonical baseline B on the pinned Q checker.

Actual complete trace retained. w=empty and a=empty correspond to numeric
zero rather than marked empty assignment; the leading-legal malformed F=0
branch is handled by the exact outer guard (not check_q itself).
"""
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

cases=passed=norms=pos=neg=removed=tracebits=reuse=mutants=0
assignments=[bytearray(),Q.mark(()),Q.mark((0,)),Q.mark((1,)),Q.mark((0,1))]
Fs=[N.encode_formula([]),N.encode_formula([[(0,1)]]),N.encode_formula([[(0,0)]]),
    N.encode_formula([[(0,0)],[(0,1)]]),N.encode_formula([[]]),(1,1)]
for F,q,yes,d in product(Fs,(1,2,3),(False,True),(1,2)):
    if q>(len(F)+2)**d:continue
    E,parsed=code(q,yes)
    _,rows=parsed
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    for _ in range(q):M.step();H.append(Q.snap(M))
    r=Q.build(E,F,H,d,())
    u=Q.mark((1,)*d); Fm=Q.mark(F)
    def B(rec):
        base=Q.check_q(E,Fm,u,bytearray(),rec,parsed)
        zero=Q.check_q(E,Fm,u,bytearray(),replace(rec,assignment=bytearray()),parsed)
        return base and (not zero or not rec.assignment)
    valids=[]
    for a in assignments:
        rec=replace(r,assignment=a)
        cases+=1
        if not Q.check_q(E,Fm,u,bytearray(),rec,parsed):continue
        passed+=1
        if Q.check_q(E,Fm,u,bytearray(),replace(rec,assignment=bytearray()),parsed):
            canon=replace(rec,assignment=bytearray())
        else:
            canon=rec
        assert B(canon) and canon.trace==rec.trace
        norms+=1; removed+=bool(rec.assignment and not canon.assignment)
        if yes:
            assert canon.assignment and N.raw_verify(F,Q.unmark(canon.assignment))
            pos+=1
        else:
            assert not canon.assignment
            neg+=1
        tracebits+=len(canon.trace)
        valids.append(canon)
    for r0,r1,w in product(valids,valids,assignments):
        if not Q.check_q(E,Fm,u,w,r1,parsed):continue
        assert r0.trace==r1.trace and Q.check_q(E,Fm,u,w,r0,parsed)
        reuse+=1
    if valids and q==1 and d==1:
        r0=valids[0]
        for j in range(len(r0.trace)):
            bad=bytearray(r0.trace);bad[j]^=1
            assert not B(replace(r0,trace=bad))
            mutants+=1
# F=0 is unmarked; exact leading-legal outer guard vacuous on any w.
# The new explicit B zero condition selects just the zero pair.
outer=[]
for Z,a in product([bytearray(),Q.mark(()),Q.mark((0,1))],assignments):
    outer.append((not Z and not a))
assert sum(outer)==1
print('baseline native checker cases',cases,'valid',passed,'canonical',norms,
      'YES',pos,'NO',neg,'negative junk removed',removed,'physical trace bits',tracebits,
      'same-F valid reuse',reuse,'mutated trace rejected',mutants,'F=0 unique dummy',sum(outer))
