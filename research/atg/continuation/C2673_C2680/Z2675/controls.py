"""Native exact finite transcript/guard controls, no general symbolic Cook compiler."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
P=R/'C2545_C2552/R2545'
neg=(P/'small.raw.bits').read_bytes();q=(P/'small.ef.bits').read_bytes()
sat=bytes(Q.mark(Q.N.encode_formula([])));w=bytes(Q.mark(()))
assert EF.check_ef(neg,q) and not EF.check_ef(neg,q[:-1])
assert Q.val(sat,w) and not Q.val(neg,w)
checks=2;rejects=0
# Fixed paid c=1 candidate roster exhaustive for marked numeric codes.
# Native EF accepts only genuine marked proofs; all codes are checked.
for i in range(1<<len(neg)):
    p=bytes((i>>j)&1 for j in range(i.bit_length()))
    assert not EF.check_ef(neg,p)
    rejects+=1
# Prior negative CNF formula is falsehood of an empty satisfiable source;
# its actual falsifier gives one legal bad prefix. The next source is
# genuinely unsatisfiable and has no proof under physical cap 7.
assert Q.val(sat,w)
checks+=1
# Nontrivial tiny meta-guard formula: a separately paid three-bit reply
# candidate roster; every candidate fails the actual negative receipt test.
# Encode full blocking truth table without simplifying to an empty clause.
m=3;cs=[]
for i in range(1<<m):
    p=bytes((i>>j)&1 for j in range(i.bit_length()))
    assert not EF.check_ef(neg,p)
    cs.append(tuple((j+1)*(1 if not (i>>j&1) else -1) for j in range(m)))
raw=bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,x>0) for x in c] for c in cs])))
for i in range(1<<m):
    a=bytes(Q.mark(tuple((i>>j)&1 for j in range(m))))
    assert not Q.val(raw,a);checks+=1
# Actual ER resolution proof of all truth-table blocking clauses:
# resolve pairs differing on the last remaining variable.
db=list(map(frozenset,cs));records=[];idx={c:i for i,c in enumerate(db)}
for k in range(m,0,-1):
    for i in range(1<<(k-1)):
        C=frozenset((j+1)*(1 if not(i>>j&1) else -1) for j in range(k-1))
        A=C|{k};B=C|{-k}
        r=['s',idx[A],idx[B],k,sorted(C)]
        records.append(r);idx[C]=len(db);db.append(C)
er=EF.N.encode_proof(records,idx[frozenset()])
assert EF.N.check_er_native(raw,er)
meta=EF.convert(raw,er)
assert EF.check_ef(raw,meta) and not EF.check_ef(raw,meta[:-1])
print("actual marked Val comparisons",checks,"literal c=1 candidate EF proof-code rejections",rejects)
print("native nontrivial 3-bit paid-roster clauses",len(cs),"actual ER resolution records",len(records),
      "ER bits",len(er),"converted literal EF bits",len(meta),"actual EF accept/reject checks",4)
