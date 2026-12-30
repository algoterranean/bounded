"""A literal one-round bounded Q subgame: actual physical records in matrix."""
from pathlib import Path
from itertools import product
import sys,dataclasses
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2001_C2008/G2004'),str(B/'C2537_C2544/R2537')]
import packed_q as Q
import native_prefix as P
N=Q.N
F0=N.encode_formula([[(0,True)],[(0,True)]])
F1=N.encode_formula([[(0,True)],[(0,False)]])
assert len(F0)==len(F1) and F0!=F1
E=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
p=N.parse(E,5);q,R=p
def rec(F,x):
    M=N.Machine(F,5,q,lambda s,a,b:R[N.scan_index(s,a,b)])
    H=[Q.snap(M)];M.step();H.append(Q.snap(M))
    return Q.build(E,F,H,1,(x,))
r0=rec(F0,True);r1=rec(F1,True)
assert (r0.q,r0.b,r0.n,r0.t,r0.d,r0.yes)==(r1.q,r1.b,r1.n,r1.t,r1.d,r1.yes)
assert r0.trace==r1.trace and r0.clock==r1.clock
# Explicit q-selector (variable0), genuine assignment bit (variable1);
# fixed physical row/clock and marked assignment terminal bit all paid.
fixed=tuple(r0.trace)+tuple(r0.clock)+(1,)
# Typed numerical headers use their explicit widths, not an invented opaque
# concatenated original Q codec. This is a finite propositional encoding.
for v in (r0.q,r0.b,r0.n,r0.t,r0.d,int(r0.yes)):
    fixed+=tuple(N.bits(v,max(1,v.bit_length())))
H=[[(1,True)],[(0,False),(1,False)]]+[[(2+i,bool(b))] for i,b in enumerate(fixed)]
raw=N.encode_formula(H)
assert P.parse_raw(Q.mark(raw)) is not None
width=2+len(fixed)
def verify_matrix(c,x,fields):
    return N.raw_verify(raw,(c,x)+tuple(fields))
controls=0
for c,x in product((False,True),repeat=2):
    F=(F1 if c else F0)
    rr=rec(F,x)
    good=Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(()),rr,p)
    assert good==verify_matrix(c,x,fixed)
    controls+=1
    # One corrupted bit of trace or clock is always rejected natively.
    for attr in ('trace','clock'):
        b=getattr(rr,attr).copy()
        for j in range(len(b)):
            b[j]^=1
            bad=dataclasses.replace(rr,**{attr:b})
            assert not Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(()),bad,p)
            off=0 if attr=='trace' else len(rr.trace)
            f=list(fixed);f[off+j]^=1
            assert not verify_matrix(c,x,f)
            b[j]^=1;controls+=1
# Actual Q-resolution refutation: resolve existential witness bit1 on
# actual input lines x and (not q or not x), derive not q. Only universal
# q remains; reduce, yielding empty. Physical clauses retained, not erased.
def clause(c):return frozenset(c)
a,b=map(clause,H[:2]);pivot=(1,True)
assert pivot in a and (1,False) in b
C=(a-{pivot})|(b-{(1,False)})
assert C==frozenset({(0,False)}) and not any((i,not s) in C for i,s in C)
assert all(i==0 for i,s in C) # q is universal, all other vars existential after
print('actual bounded Q subgame raw matrix bits',len(raw),'vars',width,
      'explicit physical-field bits',len(fixed),'Q-res input lines',len(H),
      'derived resolution+UR',2,'native matrix/Q equivalence and one-bit tamper checks',controls)
