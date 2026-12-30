#!/usr/bin/env python3
"""Exhaustive truth-table controls for witness-preserving circuit CNF
projection, exact helped projection and finite specialization escape."""
from itertools import product
from random import Random
rng = Random(1117)

def bits(n):
    return list(product((0,1), repeat=n))

def cnf_for_table(n, table):
    # For each false input row, one clause forbids exactly the row.
    # Small finite control of witness-preserving projection, not
    # asymptotically efficient general Cook-Levin implementation.
    return [tuple((i+1) if b==0 else -(i+1) for i,b in enumerate(v))
            for v in bits(n) if v not in table]

def sat(cnf, v):
    return all(any(v[abs(i)-1] == (i>0) for i in c) for c in cnf)

count=0
for n in range(1,4):
    B=bits(n)
    W=bits(2)
    allrows=[z+w for z in B for w in W]
    for _ in range(200):
        G={z for z in B if rng.randrange(2)}
        V={r for r in allrows if rng.randrange(2)}
        E={r for r in V if r[:n] in G}
        cnf=cnf_for_table(n+2,E)
        for r in allrows:
            assert sat(cnf,r)==(r in E)
            if sat(cnf,r):
                assert r[:n] in G and r in V
            if r[:n] in G and r in V:
                assert sat(cnf,r)
            count+=1
        # Universal helped preservation is independent of projection:
        # an arbitrary actual transformer/hint success table.
        S={r for r in allrows if rng.randrange(2)}
        assert all(r in S for r in E)==all(
            r in S for r in allrows if r[:n] in G and r in V)
print(f'{count} actual finite CNF witness projection checks; 600 finite helped-preservation controls')

# Finite analog: neighborhoods consist of all subsets of parameter space.
# In discrete finite topology the closure of positives is positives; escaping
# requires a genuine infinite limit, not arbitrary finite data.
total=0
for n in range(1,8):
    for mask in range(1<<n):
        P={i for i in range(n) if mask>>i&1}
        for q in range(n):
            guards=[{i for i in range(n) if k>>i&1}
                    for k in range(1<<n) if k>>q&1]
            assert all(bool(g&P) for g in guards)==(q in P)
            total+=1
print(f'{total} finite neighborhood/escape controls')
