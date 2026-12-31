"""Finite signed source control with actual old native Val and Q.
Roster is a tiny explicit address-circuit fragment, NOT the asymptotic
SAT-oracle circuit enumeration or a hardness experiment."""
from pathlib import Path
from itertools import product
from math import isqrt
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
# Tables indexed by the full four-bit physical address.
U=list(product((0,1),repeat=4)); n=len(U)
roster={tuple([0]*n),tuple([1]*n)}
for i in range(4):
    roster.add(tuple(x[i] for x in U))
    roster.add(tuple(1-x[i] for x in U))
# Every binary truth function of two address bits, as single toy gate.
for i in range(4):
    for j in range(4):
        for bits in product((0,1),repeat=4):
            roster.add(tuple(bits[2*x[i]+x[j]] for x in U))
# Fixed real raw CNF SAT-query template, one oracle gate with two input wires.
# It is true iff the two signed unit clauses agree.
satcalls=0
for i in range(4):
    for j in range(4):
        vals=[]
        for x in U:
            f=tuple(N.encode_formula([[(0,bool(x[i]))],[(0,bool(x[j]))]]))
            b=any(N.raw_verify(f,(w,))for w in (0,1))
            assert b==(x[i]==x[j]); vals.append(int(b));satcalls+=1
        roster.add(tuple(vals))
# Parity involves all four inputs, beyond these toy single-gate tables.
w=tuple(sum(x)%2 for x in U)
assert w not in roster
F=tuple(N.encode_formula([[(j,bool(w[j]))]for j in range(n)]))
assert N.raw_verify(F,w)
for v in roster: assert not N.raw_verify(F,v)
bad=tuple(1-b for b in w);assert not N.raw_verify(F,bad)
# Actual historical dense fixed NO native machine: the exact same physical
# firstRecord and clipped clock are used for the two raw-equal challenges.
q=1
row=N.Row(q+1,(0,0,0,0,0)+(1,)*6)
rows=tuple(row for a in range(4)for _ in product(range(3),repeat=5))
E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
M=N.Machine(F,5,q,lambda s,a,ww:rows[N.scan_index(s,a,ww)])
snap=[P.snap(M)];M.step();snap.append(P.snap(M)); assert M.s==q+1
rec=P.build(E,F,snap,1)
u=P.mark((1,))
assert P.check_trace(E,P.mark(F),1,rec.trace,False,(q,rows))
assert P.check_clock(len(F),1,1,rec.clock)
assert P.check_q(E,P.mark(F),u,P.mark(bad),rec,(q,rows))
assert not P.check_q(E,P.mark(F),u,P.mark(w),rec,(q,rows))
print('finite address roster',len(roster),'actual SAT gate evaluations',satcalls,
      'actual unique-witness raw bits',len(F),'rejected Val roster',len(roster),
      'actual same NO receipt challenge outcomes',True,False,
      'code bits',len(E),'trace bits',len(rec.trace),'clock bits',len(rec.clock))
# Symbolic exact logarithm schedule; no giant physical d or m table allocation.
cases=0;maxr=0
for p in (64,128,256,512,1024,2048,4096):
    for r in range(1,9):
        for C in (3,5,8):
            K=C+3; ls=[p]
            for i in range(r-1): ls.append(K*ls[-1]**2)
            dlog=(1<<p)//100
            if C*ls[-1]**2>dlog:continue
            for j,l in enumerate(ls):
                assert C*l*l<=dlog
                if j+1<r: assert C*l*l+10<=ls[j+1]
                z=l
                for i in range(j):
                    assert z%K==0
                    u=isqrt(z//K); assert K*u*u==z;z=u
                assert z==p
            cases+=1;maxr=max(maxr,r)
print('square-log paid schedules',cases,'max finite rounds checked',maxr,
      'exact reverse root recovery at every stage')
