"""Differential controls for physically paid elapsed carrier → full old trace.

The numeric carrier has t bits, NOT a binary number of value t. This is
a mirror using the pinned actual native simulator and Q packer; no claim
of extracting the formed Lean code or compact random access.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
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
    return N.serialize(rows,q,5)

def replay(E,F,T):
    q,rows=N.parse(E,5)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    for _ in range(T):M.step();H.append(Q.snap(M))
    return Q.pack(E,F,H)

def emit(E,Fmarked,Tcarrier):
    if not Fmarked:return bytearray()
    F=Q.unmark(Fmarked)
    return replay(E,F,len(Tcarrier))

cases=bits=carriers=rejects=corrupts=0
for q,yes,F in product(range(1,9),(False,True),
    [N.encode_formula([]),N.encode_formula([[(0,1)]]),
     N.encode_formula([[(0,0)],[(0,1)]]),(0,1,0,1)]):
    E=code(q,yes); Fm=Q.mark(F)
    Z=replay(E,F,q)
    t=next(j for j in range(len(Z)+1) if Q.shape(q,len(F),j)==len(Z))
    assert t==q
    T=[0]*(t-1)+[1]
    assert len(T)==t
    for alt in [T,[1]*t]:
        assert emit(E,Fm,alt)==Z
        carriers+=1
    assert Q.check_trace(E,Fm,t,Z,yes,N.parse(E,5))
    # Wrong elapsed carrier must not yield an accepted genuine first-terminal
    # record, even though the actual bounded row emitter is total.
    for badt in [max(0,t-1),t+1]:
        badT=[1]*badt
        # Q.check_trace accepts exactly live-prefix then terminal; check T=0
        # initial row is never the desired terminal, even if pack works.
        try:
            badZ=emit(E,Fm,badT)
        except AssertionError:
            # This pinned Python packer refuses nonterminal final rows.
            pass
        else:
            assert not Q.check_trace(E,Fm,badt,badZ,yes,N.parse(E,5))
        rejects+=1
    bad=bytearray(Z);bad[-1]^=1
    assert not Q.check_trace(E,Fm,t,bad,yes,N.parse(E,5))
    corrupts+=1
    assert emit(E,[],T)==bytearray()
    cases+=1;bits+=len(Z)
print('actual physically paid trace reconstruction cases',cases,'carrier variants',carriers,
      'full trace bits',bits,'wrong horizons rejected',rejects,'bad trace marker rejected',corrupts)
