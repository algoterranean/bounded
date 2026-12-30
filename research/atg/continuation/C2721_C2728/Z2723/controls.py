"""Finite canonical-pair degree reserve controls, plus cap/taut guard calibration.
Abstract pair fixtures do not prove EF immunity or P-inseparability."""
from pathlib import Path
import sys,itertools,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
rng=random.Random(2723)
checks=0
for _ in range(24):
    a,b=set(),set()
    for x in range(64):
        k=rng.randrange(3)
        if k==0:a.add(x)
        if k==1:b.add(x)
    a2={(0,x) for x in a};b2={(0,x) for x in b}
    reserve={(1,x) for x in range(64)}
    assert not reserve&a2 and not reserve&b2 and not a2&b2
    for x in range(64):
        assert ((0,x) in a2)==(x in a)
        assert ((0,x) in b2)==(x in b)
        checks+=2
# Actual literal selected historical checker c=1 fixture (not ordinary EF numbering).
P=R/'C2545_C2552/R2545'; phi=(P/'small.raw.bits').read_bytes()
proof=(P/'small.ef.bits').read_bytes()
assert EF.check_ef(phi,proof)
cap=len(phi)
for n in range(1<<cap):
    p=bytes((n>>j)&1 for j in range(n.bit_length()))
    assert len(p)<=cap and not EF.check_ef(phi,p)
# The actual proof-domain Cook-like explicit exhaustive blocking formula
# has every possible candidate input as a violating assignment.
# Formula variables are physical proof bits; actual raw unary names paid.
clauses=[]
for bits in itertools.product((0,1),repeat=cap):
    clauses.append([(j,not bool(b)) for j,b in enumerate(bits)])
guard=bytes(Q.mark(Q.N.encode_formula(clauses)))
for bits in itertools.product((0,1),repeat=cap):
    assert not Q.val(guard,bytes(Q.mark(bits)))
assert len(guard)>cap
print('tag promise reductions',checks,'reserved finite gap members',24*64)
print('actual historical capped proof rejections',1<<cap,'actual native guard assignment rejects',1<<cap,
      'row proof cap',cap,'guard raw precision bits',len(guard),'selected accepted row proof bits',len(proof))
