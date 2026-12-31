"""Actual original native serialize/parse and transition tests for loader.
Template is a literal one-state copy-to-output, not the universal source interpreter."""
from pathlib import Path
from itertools import product
import sys,random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
import native_wrapper1130 as N
C=tuple(N.Row(1 if a==0 else 0,(a,b,1,1 if a==0 else 2,1,a))
        for i,a,b in product(range(4),range(3),range(3)))
Q=1
def gen(p):
    k=2*len(p)+1
    pre=[]
    for s in range(k):
        for i,a,b in product(range(4),range(3),range(3)):
            pre.append(N.Row(s+1,(p[s]+1,b,1,2,1,0) if s<len(p)
                              else (a,b,1,0 if s<2*len(p) else 1,1,0)))
    rows=tuple(pre)+tuple(N.Row(k+r.dest,r.actions) for r in C)
    return k+Q,rows
rnd=random.Random(3647)
cases=[p for n in range(6) for p in product((0,1),repeat=n)]
cases += [tuple(rnd.randrange(2) for _ in range(n)) for n in range(6,65)]
runs=steps=rows_n=0
for p in cases:
    q,rows=gen(p); E=N.serialize(rows,q,2)
    assert N.parse(E,2)==(q,rows)
    assert len(E)<=q+2+36*q*(q+14)
    for raw in ((),(0,),(1,0,0)):
        M=N.Machine(raw,2,q,lambda s,i,w:rows[N.scan_index(s,i,w)])
        k=2*len(p)+1
        for _ in range(k):M.step()
        assert M.s==k and M.head==[0,0] and M.h==0 and M.out==[]
        assert tuple(M.tapes[0].get(i,0) for i in range(len(p)))==tuple(b+1 for b in p)
        assert M.tapes[0].get(len(p),0)==0 and not any(M.tapes[1].values())
        assert M.run(k+len(p)+1)==q and M.out==list(p)
        assert M.t==k+len(p)+1
        runs+=1;steps+=M.t
    rows_n+=len(rows)
print(f"Actual parsed native loader + shifted output template: {runs} runs; {steps} transitions; {rows_n} serialized rows; all exact; no universal interpreter fixture claimed.")
