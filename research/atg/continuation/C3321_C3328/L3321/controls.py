"""Actual ordinary native table cap controls; internal-power formula finite check."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def code(steps,yes):
    q=steps
    rows=[N.Row(s+1 if s+1<q else q+(not yes),(*w,1,1,1,1,1,1))
          for s in range(q)for a in range(4)for w in product(range(3),repeat=5)]
    return N.serialize(rows,q,5),tuple(rows)
cnt=0;live=term=0
for steps,yes in product(range(1,5),(False,True)):
    E,table=code(steps,yes);q=steps;p=N.parse(E,5);assert p is not None
    for F in [(),(0,),(0,0,0,0,0,1)]:
        for T in range(0,6):
            M=N.Machine(F,5,q,lambda s,a,w:table[N.scan_index(s,a,w)])
            rows=[Q.snap(M)]
            while M.t<T and M.s<q:
                M.step();rows.append(Q.snap(M))
            if T<steps:
                assert M.s<q and M.t==T;live+=1
            else:
                assert M.s==q+(not yes) and M.t==steps
                Z=Q.pack(E,F,rows)
                assert Q.check_trace(E,Q.mark(F),M.t,Z,yes,p)
                assert not Q.check_trace(E,Q.mark(F),M.t,Z,not yes,p)
                term+=1
            cnt+=1
print('actual arbitrary native raw-cap comparisons',cnt,'live',live,'terminal',term)
# finite Nat controls only: e small abstraction, not enumerating actual enormous code index
m=0
for n,e,a,d,c in product(range(5),range(5),range(4),range(4),range(1,4)):
    B=n+2;h=a*d+e+1;s=B**h
    assert e<s and B<=s
    assert (B**a)**d<=s
    assert (s+B)**c<=B**((h+1)*c)
    m+=1
print('stage arithmetic exact finite controls',m)
