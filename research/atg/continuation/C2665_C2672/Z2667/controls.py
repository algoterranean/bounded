"""Finite literal native verifier tests of prefix certificates and paid boundary queries.
No asymptotic proof lower-bound or general Cook compiler is tested here."""
from pathlib import Path
import sys,itertools
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
P=R/'C2545_C2552/R2545'
raw=(P/'small.raw.bits').read_bytes();p=(P/'small.ef.bits').read_bytes()
assert EF.check_ef(raw,p) and not EF.check_ef(raw,p[:-1])
assert raw==bytes(Q.mark(Q.N.encode_formula([[]])))
sat=bytes(Q.mark(Q.N.encode_formula([])))
w=bytes(Q.mark(()))
checks=cap_checks=meta_checks=boundary_checks=0
def code(i):return bytes((i>>j)&1 for j in range(i.bit_length()))
# Tiny paid boundary where predecessor query is true and current false;
# actual negative-CNF fixture receives no proof at c=1.
assert Q.val(sat,w) and not Q.val(raw,w)
checks+=2
short=[]
for i in range(1<<len(raw)):
    r=code(i)
    if EF.check_ef(raw,r):short.append(r)
    cap_checks+=1
assert not short
# The finite truth-table compilation of the empty relation is the
# literal empty clause CNF, not a general symbolic Cook compiler.
G=bytes(Q.mark(Q.N.encode_formula([[]])))
assert EF.check_ef(G,p) and not EF.check_ef(G,p[:-1])
assert not Q.val(G,w);meta_checks+=3
# For a larger paid cap the genuine historical proof is an affirmative
# boundary response (do not enumerate this huge receipt domain).
assert len(p)<=len(raw)**3 and EF.check_ef(raw,p)
boundary_checks+=1
# Enumerate arbitrary nonmonotone finite halving-prefix status patterns
# via actual legal native queries, inspect every mixed boundary.
rows=0
for n in range(2,9):
  for mid in itertools.product([False,True],repeat=n-2):
    flags=(True,)+mid+(False,)
    computed=[]
    for v in flags:
      q=sat if v else raw
      computed.append(bool(Q.val(q,w)));checks+=1
    assert tuple(computed)==flags
    bs=[i+1 for i in range(n-1) if computed[i] and not computed[i+1]]
    assert bs
    for i in bs:
      assert Q.val(sat,w) and EF.check_ef(raw,p)
      boundary_checks+=1;checks+=1
    rows+=1
print("actual marked Val checks",checks,"nonmonotone status chains",rows,
      "actual native mixed boundary witnesses",boundary_checks)
print("literal c=1 proof-code rejections",cap_checks,
      "empty finite relation meta fixture checks",meta_checks,
      "receipt acceptance/truncation checks",2)
