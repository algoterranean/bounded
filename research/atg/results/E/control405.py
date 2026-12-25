"""Finite controls for E405 (not proofs of the asymptotic switching theorem)."""
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "baseline" / "Track_A"))
from checks import cnf, V, table, read_table, run

maps = [(0, 0), (1, 1), (0, 1), (1, 0)]
repair_cases = 0
for t in range(6):
    for seq in product(maps, repeat=t):
        P = [0]
        for f in seq:
            P.append(P[-1] ^ int(f == (1, 0)))
        for a0 in (0, 1):
            path = [a0]
            for f in seq:
                path.append(f[path[-1]])
            for i in range(t+1):
                r = max([0] + [r for r in range(1, i+1) if seq[r-1][0] == seq[r-1][1]])
                v = a0 if r == 0 else seq[r-1][0]
                assert path[i] == v ^ P[i] ^ P[r]
            repair_cases += 1

native_cases = 0
for r in range(1, 7):
    F = cnf([[1]] * r)
    assert V(F, "1")
    for z in product((0, 1), repeat=r):
        q = 2*(r+1)
        def rule(s, scan, a, b):
            i,p = divmod(s,2)
            dest = 2*(i+1)+(p ^ z[i]) if i < r else q+1
            return dest,a,b,1,1,1,0
        e = table(q,rule)
        _, rules = read_table(e)
        # Check both envelope slots' actual blank/left-sentinel transitions.
        for i in range(r+1):
            for p in (0,1):
                src = 2*i+p
                action = rules[((src*4+0)*3+0)*3+0]
                expected = 2*(i+1)+(p^z[i]) if i<r else q+1
                assert action == (expected,0,0,1,1,1,0)
        s=0
        for i in range(r):
            s=rules[((s*4+0)*3+0)*3+0][0]
        assert s == 2*r+sum(z)%2
        assert run(e,F)==(False,"",r+1)
        native_cases += 1

rng = Random(405)
route_cases = 0
for w in range(2,8):
    for k in range(1,5):
        for _ in range(12):
            P=[]
            for j in range(k):
                p=list(range(w)); rng.shuffle(p); P.append(p)
            def endpoint(p,source):
                for layer in p:
                    source=layer[source]
                return source
            for source in range(w):
                for untouched in range(k):
                    x = endpoint(P[:untouched],source)
                    seen=set()
                    for target in range(w):
                        # Swap exactly two destination values of the untouched layer.
                        Q=[p.copy() for p in P]
                        u=Q[untouched].index(target)
                        Q[untouched][x],Q[untouched][u]=Q[untouched][u],Q[untouched][x]
                        assert all(Q[j]==P[j] for j in range(k) if j!=untouched)
                        seen.add(endpoint(Q,source))
                    assert seen==set(range(w))
                    route_cases += 1
print(f"E405 controls passed: {repair_cases} width-two repair paths, {native_cases} actual native parity tables, {route_cases} free-layer routing cases")
