"""Toy full stage scheduling with actual old Val and literal EF certificates.
No claim this is universal machine or a native compiled Levin runtime.
"""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(BASE/'C2745_C2752/D2746'),str(BASE/'C2737_C2744/D2738')]
from parameterized import omission_cnf,eval_c
import native_prefix as R
import ef_signed as EF
Q=R.S.ctx["Q"]
P=BASE/'C2745_C2752/D2746'
negative=(P/'parameter.raw.bits').read_bytes()
proof=(P/'parameter.ef.bits').read_bytes()
positive=(P/'parameter.positive.bits').read_bytes()
C=(2,[(0,1),(0,0),(1,1)],(0,1,2))
# Recover a real marked positive witness for exactly that raw word.
witness=None
for s in range(4):
    f=omission_cnf(C,eval_c(C,s))
    if f.marked()==positive:
        v=f.extend(s)
        witness=bytes(Q.mark(tuple(int(v[i]) for i in range(1,f.n+1))))
        break
assert witness is not None and Q.val(positive,witness)
assert not Q.val(negative,witness)
assert EF.check_ef(negative,proof) and not EF.check_ef(positive,proof)
# Tiny example program language; program lengths are actual bits, execution
# costs equal output byte count in this toy, not physical native machine steps.
progs={'0':(True,witness),'10':(False,proof),'11':(False,proof[:-1])}
def verify(raw,sign,cert):
    return bool(Q.val(raw,cert)) if sign else EF.check_ef(raw,cert)
def schedule(raw):
    total=0;checked=0
    for K in range(25):
        stage=sum((1<<l)*(1<<(K-l)) for l in range(K+1))
        assert stage==(K+1)*(1<<K);total+=stage
        # all unspecified bit programs in the toy language halt without output.
        for p,(sign,cert) in progs.items():
            if len(p)<=K and len(cert)<=1<<(K-len(p)):
                checked+=1
                if verify(raw,sign,cert):
                    return sign,K,total,checked,p
    raise AssertionError("no verified certificate")
for raw,expect in ((positive,True),(negative,False)):
    sign,K,budget,checks,p=schedule(raw)
    assert sign==expect
    assert K==len(p)+(len(progs[p][1])-1).bit_length()
    print("YES" if sign else "NO",f"first paid stage {K}, certificate {len(progs[p][1])} bits, literal verifier calls {checks}, stratum budget prefix {budget}.")
count=0
for K in range(51):
    for l in range(K+1):
        assert (1<<l)*(1<<(K-l))==1<<K;count+=1
print(f"PASS {count} arithmetic schedule checks, actual positive Val and native EF negative proofs; cross-target candidates rejected.")
