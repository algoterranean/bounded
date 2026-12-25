#!/usr/bin/env python3
"""Finite actual-native-checker controls for monotone projected dialogue closure."""
import hashlib
import random
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"baseline"/"Track_A"))
from checks import cnf, parse, V

def solve(q, g):
    M = {}
    passes = 0
    prefixes = [set() for _ in range(q)]
    insertion_pairs = set()
    while True:
        passes += 1
        prefix = ()
        pairs = []
        for i in range(q):
            prefixes[i].add(prefix)
            F, a = g(i, prefix)
            if V(F,a) and F not in M:
                assert (i,prefix) not in insertion_pairs
                insertion_pairs.add((i,prefix))
                M[F] = a
                break
            r = (1,M[F]) if F in M else (0,"")
            pairs.append((F,a,r))
            prefix += (r,)
        else:
            assert all((r[0] and V(F,r[1])) or (not r[0] and not V(F,a)) for F,a,r in pairs)
            assert all(len(s)<=2**i for i,s in enumerate(prefixes))
            assert passes<=2**q and len(M)==passes-1
            return M,passes

# Explicit repeated-key upgrade after a separate key acquires a witness.
F1=cnf([[1]])
F2=cnf([[-1]])
def explicit(i,p):
    if i==0: return F1,"0"
    if i==1: return F2,"0"
    return F1,("1" if p[1][0] else "0")
M,p=solve(3,explicit)
assert M=={F1:"1",F2:"0"} and p==3

# Random deterministic finite dialogue functions on actual native formulas.
rng=random.Random(772)
forms=[cnf([[1]]),cnf([[-1]]),cnf([[1,-1]]),cnf([[1],[-1]])]
forms.extend(cnf([[rng.choice([-3,-2,-1,1,2,3]) for _ in range(rng.randrange(1,5))]
                  for _ in range(rng.randrange(1,5))]) for _ in range(72))
max_passes=total_passes=cases=0
for q in range(1,9):
    for salt in range(500):
        def g(i,p):
            d=hashlib.sha256(repr((q,salt,i,p)).encode()).digest()
            F=forms[int.from_bytes(d[:2],"little")%len(forms)]
            _,m=parse(F)
            a="".join(str((d[2]>>j)&1) for j in range(m))
            return F,a
        _,p=solve(q,g)
        max_passes=max(max_passes,p)
        total_passes+=p
        cases+=1
print(f"closure772 PASS: explicit repeated-key upgrade; {cases:,} deterministic dialogues; {total_passes:,} total passes; max {max_passes} passes")
