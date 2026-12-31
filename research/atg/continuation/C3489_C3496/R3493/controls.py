"""Finite roster experiment: actual historical raw Val and native EF replies.
No claim roster exhausts all possible proofs. Build exact explicit prefix
CNF from the finite roster, not a generic Cook compiler."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3473_C3480/R3477'),str(R/'C2537_C2544/D2538')]
from producer import *
import ef_signed as EF

def raw_of(f):return mark(N.encode_formula([tuple((abs(p)-1,p>0)for p in sorted(C))for C in f]))
Y=raw_of([(1,)])
N0=raw_of([(1,),(-1,)])
# Actual EF proof on N0, produced from literal ER.
packet,_,_=produce(N0)
er=packet[1:]
ef=EF.convert(N0,er)
assert EF.check_ef(N0,ef)
# Both choices have actual valid meaning on Y and N0 respectively.
roster=(bytes([1,1,1]),bytes([0])+ef)
cap=max(map(len,roster))
def accept(F,p):
    if len(p)>cap:return False
    if p[0]:return p[-1]==1 and N.raw_verify(F[:-1],p[1:-1])
    return EF.check_ef(F,p[1:])
assert accept(Y,roster[0]) and accept(N0,roster[1])
assert not accept(N0,roster[0]) and not accept(Y,roster[1])
# Closed game has deterministic student depending on prior exact packets.
# A third genuine formula (SAT with only 00) has no accepted packet
# in this SMALL roster. This is not a global absence-of-proof claim.
dead=raw_of([(-1,),(-2,)])
assert not any(accept(dead,p)for p in roster)
counts=[0,0,0,0,0,0]
for stop in range(0,8):
    q=8
    def student(prefix):
        if len(prefix)>=stop:return dead
        return Y if (sum(prefix)+len(prefix)+stop)%2==0 else N0
    def valid(bits):
        return all(accept(student(bits[:i]),roster[b]) for i,b in enumerate(bits))
    # exact finite roster existence, standing in for NP decision queries
    def reach(j):
        counts[0]+=1
        return any(valid(bits)for bits in product((0,1),repeat=j))
    lo,hi=0,q;assert reach(lo)and not reach(hi);calls=0
    while hi-lo>1:
        mid=(lo+hi)//2;calls+=1
        if reach(mid):lo=mid
        else:hi=mid
    assert lo==stop and calls<=3
    counts[1]+=calls
    # Generate literal CNF forbidding invalid complete response strings.
    # At hi=stop+1 EVERY such tuple is invalid. Every raw assignment
    # row agrees exactly with explicit accept/reject checks.
    f=[]
    for bits in product((0,1),repeat=hi):
        v=valid(bits)
        if not v:f.append(tuple(-(i+1) if b else i+1 for i,b in enumerate(bits)))
    raw=raw_of(f)
    for bits in product((0,1),repeat=hi):
        assert N.raw_verify(raw[:-1],bits)==valid(bits);counts[2]+=1
    assert len(f)==1<<hi
    db=ProofDB(f)
    leaves={b:i for i,b in enumerate(product((0,1),repeat=hi))}
    for p in range(hi,0,-1):
        leaves={b:db.res(leaves[b+(0,)],leaves[b+(1,)],p)
                for b in product((0,1),repeat=p-1)}
    proof=db.encoded(leaves[()]);assert check_er_native(raw,proof)
    nativeEF=EF.convert(raw,proof);assert EF.check_ef(raw,nativeEF)
    assert not EF.check_ef(raw,nativeEF[:-1])
    counts[3]+=len(db.recs);counts[4]+=len(proof);counts[5]+=len(nativeEF)
    if stop==3:
        Path(__file__).with_name('sample.raw.bits').write_bytes(raw)
        Path(__file__).with_name('sample.er.bits').write_bytes(proof)
print("finite actual roster prefix positions",8,"existence calls",counts[0],"bisection calls",counts[1],"raw truth rows",counts[2],"ER records",counts[3],"ER bits",counts[4],"EF bits",counts[5])
print("terminal roster exhaustion only; genuine missing SAT witness exists",N.raw_verify(dead[:-1],(0,0)))
