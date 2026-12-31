"""Exact historical native Q differential controls for full Z,a projection.

The Python fixture uses the unchanged pinned native Q checker; it is not
an extracted Lean model or a test of the external Cobham theorem.
"""
from pathlib import Path
import sys
from itertools import product
from functools import lru_cache
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

@lru_cache(None)
def chain(q, yes):
    rows=[]
    for s in range(q):
        dest=s+1 if s+1<q else q+(not yes)
        rows.extend([N.Row(dest,(0,)*5+(1,)+(1,)*5)]*(4*3**5))
    return tuple(N.serialize(rows,q,5))

@lru_cache(None)
def infer(q,n,L):
    return next((t for t in range(L+1) if Q.shape(q,n,t)==L),None)

@lru_cache(None)
def parse(E):
    return N.parse(E,5)

def recover(E,F,d,Z,a):
    parsed=parse(E)
    if parsed is None: return None
    q,_=parsed
    t=infer(q,len(F),len(Z))
    if t is None or t<1: return None
    # Sign is a decoded historical terminal flag, not an additional guessed word.
    base=(q+2)*N.width(q)
    step=q+2+len(F)+2+15*(t+1)
    s=Q.unhot(Z[base+t*step:base+t*step+q+2])
    if s not in (q,q+1):return None
    v=1;K=bytearray()
    for _ in range(d+1):
        K.extend(Q.hot(t+1,v));v=min(t,(len(F)+2)*v)
    K.append(1)
    return Q.Certificate(q,N.width(q),len(F),t,d,s==q,Z,K,a)

total=accepts=rejects=tracebits=clockbits=corrupts=badlength=0
for (F,ass),q,yes,d,submitted in product(
    [(N.encode_formula([]),()),(N.encode_formula([[(0,1)]]),(1,)),
     (N.encode_formula([[(0,0)]]),(0,)),(N.encode_formula([[]]),()),((1,1),())],
    range(1,5),(False,True),(1,2),[(),(0,),(1,)]):
    E=chain(q,yes); parsed=parse(E); _,rows=parsed
    if q>(len(F)+2)**d: continue
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    history=[Q.snap(M)]
    for _ in range(q):M.step();history.append(Q.snap(M))
    original=Q.build(E,F,history,d,ass)
    Fm=Q.mark(F);u=Q.mark((1,)*d);w=Q.mark(submitted)
    projected=recover(E,F,d,original.trace,original.assignment)
    assert projected is not None
    assert projected.t==original.t and projected.q==original.q and projected.b==original.b and projected.n==original.n
    assert projected.trace==original.trace and projected.assignment==original.assignment and projected.clock==original.clock and projected.yes==original.yes
    ok=Q.check_q(E,Fm,u,w,original,parsed)
    assert ok==Q.check_q(E,Fm,u,w,projected,parsed)
    total+=1;accepts+=ok;rejects+=not ok;tracebits+=len(original.trace);clockbits+=len(original.clock)
    # Same length: corrupt marker; reconstructed redundant fields must not hide it.
    bad=bytearray(original.trace);bad[-1]=0
    rbad=recover(E,F,d,bad,original.assignment)
    assert rbad is not None and not Q.check_q(E,Fm,u,w,rbad,parsed)
    corrupts+=1
    assert recover(E,F,d,original.trace+b'\x00',original.assignment) is None
    badlength+=1
print('actual Q projection/rebuild cases',total,'accepted',accepts,'rejected',rejects,
      'trace bits retained',tracebits,'clock bits rebuilt',clockbits,
      'corrupt trace rejected',corrupts,'wrong length rejected',badlength)
