"""Finite exact signed-descent controls, actual native valuation fixtures."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
# A separator can falsely accept an UNSAT prefix; the result then has
# actual UNSAT prefix truth and D true. No cryptographic assumption tested.
def descend(rows,depth,D):
    def sat(p):return any(b and bits[:len(p)]==p for bits,b in rows)
    p=()
    if not D(p):
        assert not sat(p);return 'reject',p
    while len(p)<depth:
        if D(p+(False,)):p+=(False,)
        elif D(p+(True,)):p+=(True,)
        else:
            assert not sat(p) and D(p)
            return 'hard',p
    if sat(p):return 'witness',p
    assert D(p)
    return 'hard',p
counts={'reject':0,'hard':0,'witness':0}
prefixes=[p for i in range(3) for p in product((False,True),repeat=i)]
for vals in product((False,True),repeat=4):
    rows=list(zip(product((False,True),repeat=2),vals))
    truth={p:any(b and t[:len(p)]==p for t,b in rows) for p in prefixes}
    for extra in product((False,True),repeat=7):
        answers={p:truth[p] or extra[j] for j,p in enumerate(prefixes)}
        typ,p=descend(rows,2,answers.__getitem__)
        counts[typ]+=1
# Actual native raw CNF valuation on padded ordinary Boolean prefixes.
native=0
for clauses in ( [[(0,True)],[(0,False)]], [[(0,True),(1,False)],[(1,True)]], [[(0,False),(1,False)]] ):
    raw=bytes(Q.mark(Q.N.encode_formula(clauses)))
    for bits in product((False,True),repeat=2):
        expected=all(any(bits[j]==b for j,b in c) for c in clauses)
        assert Q.val(raw,bytes(Q.mark(bits)))==expected
        native+=1
# Historical native selected ordinary-hard-at-cap fixture, not ordinary EF numbering.
P=R/'C2545_C2552/R2545'; phi=(P/'small.raw.bits').read_bytes(); proof=(P/'small.ef.bits').read_bytes()
assert EF.check_ef(phi,proof)
for n in range(1<<len(phi)):
    p=bytes((n>>j)&1 for j in range(n.bit_length()))
    assert not EF.check_ef(phi,p)
boundaries=0
for n in range(1,8):
    for mid in product((False,True),repeat=n-1):
        signs=(True,)+mid+(False,)
        assert any(x and not y for x,y in zip(signs,signs[1:]))
        boundaries+=1
print("exact finite complete-separator descents",sum(counts.values()),counts)
print("native actual Val comparisons",native,"historical cap rejected",1<<len(phi))
print("adjacent boundary exhaustive chains",boundaries)
