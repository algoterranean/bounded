"""Real old machine / checker fixed exterior clock agreement controls."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'))
import outer as O
N, P = O.N, O.P

def native(delay, yes):
    q = delay
    rows = [N.Row(s+1 if s+1<q else q if yes else q+1,
                 (0,)*5+(1,)*6)
            for s in range(q) for _ in range(4*3**5)]
    return N.serialize(rows,q,5),(q,rows)

counts = [0,0,0,0]
for clauses in ([],[[]],[[(0,1)]],[[(0,0)]],[[(0,1)],[(0,0)]],
                [[(0,1),(1,0)],[(1,1)]]):
    F = tuple(N.encode_formula(clauses))
    width = max((v for c in clauses for v,b in c),default=-1)+1
    for delay in (1,9,24):
        for yes in (False,True):
            E, ep = native(delay,yes); q,rows=ep
            M=N.Machine(F,5,q,lambda s,a,w: rows[N.scan_index(s,a,w)])
            H=[P.snap(M)]
            while M.s<q: M.step(); H.append(P.snap(M))
            assert M.t==delay and M.s==q+(not yes)
            for k in (1,2,3):
                cap=(len(F)+2)**k
                # Independent clocked run.
                S=N.Machine(F,5,q,lambda s,a,w: rows[N.scan_index(s,a,w)])
                while S.s<q and S.t<cap: S.step()
                status=None if S.s<q else S.s==q
                assert status==(yes if delay<=cap else None)
                counts[0]+=1
                if status is None:
                    counts[1]+=1
                    # Actual terminal history exists, but its length-specific
                    # capped recurrence cannot end at the required T.
                    v=1; clock=bytearray(P.hot(delay+1,v))
                    for i in range(k):
                        v=min(delay,(len(F)+2)*v); clock.extend(P.hot(delay+1,v))
                    clock.append(1)
                    for a in product((0,1),repeat=width):
                        c=P.Certificate(q,N.width(q),len(F),delay,k,yes,
                            P.pack(E,F,H),clock,O.mark(a))
                        assert not O.qcheck(E,O.mark((1,)*k),O.mark(F),O.mark(a),O.packet(c),ep)
                        counts[2]+=1
                else:
                    for a in product((0,1),repeat=width):
                        c=P.build(E,F,H,k,a)
                        val=N.raw_verify(F,a)
                        assert O.qcheck(E,O.mark((1,)*k),O.mark(F),O.mark(a),O.packet(c),ep)==(val if status else not val)
                        counts[3]+=1
print('clocked real runs, timeout statuses, late history rejects, timely literal Q checks',counts)
