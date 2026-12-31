"""Real initialized empty marked raw input on the same generated wrapper.
The arbitrary source tables need not decide SAT: no source call is reached.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348'),str(R/'C2001_C2008/G2004')]
from rect import Rect,N
import indexed_kernel as I
import packed_q as P
cases=total=0
trajectories=set()
for q,sg,mode in product(range(1,5),range(2),range(3)):
    def row(s,a,w):
        dest=s+1 if s+1<q else q+sg
        wr=tuple((w[j]+a+j+s+mode)%3 for j in range(5))
        move=tuple((s+j+mode)%3 for j in range(5))
        return N.Row(dest,wr+((s+mode)%3,)+move)
    E=N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    X=Rect(I.IndexedKernel(E),I); dec=lru_cache(None)(X.decode_literal)
    M=N.Machine((),2,X.q,dec)
    seen=[]; entered=False
    while M.s<X.q:
        seen.append(M.s)
        assert M.s!=67 and M.s<67 and not M.out
        if M.s==13:
            entered=True
            assert M.h==1 and M.head[1]==1 and M.tapes[1].get(0)==2 and M.tapes[1].get(1)==2
        M.step();assert M.t<=256
    assert entered and M.s==X.q and not M.out and N.raw_verify((),tuple(M.out))
    trajectories.add(tuple(seen));cases+=1;total+=M.t
print('empty actual initialized search wrappers',cases,'physical transitions',total,'unique fixed-state trajectories',len(trajectories),'state path',next(iter(trajectories)))

# Legal/no-name negative raw words must not be misdescribed as positives.
for count in range(1,21):
    raw=tuple(N.encode_formula([[] for _ in range(count)]))
    assert raw and not N.raw_verify(raw,())
print('nonempty no-name negative controls',20)
