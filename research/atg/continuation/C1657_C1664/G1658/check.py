from pathlib import Path
from itertools import product
import importlib.util,sys,contextlib,io,json
# pinned real source-history diagnostic; inherited fixture controls not counted here.
p=Path(__file__).resolve().parents[2]/"C1649_C1656"/"G1650"/"check.py"
sp=importlib.util.spec_from_file_location("join1658",p)
J=importlib.util.module_from_spec(sp);sys.modules[sp.name]=J
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(J)
Q=J.Q;enc,parse,mark,verify=J.enc,J.parse,J.mark,J.verify
F=enc((((0,1),),));K=enc(tuple(parse(F))+(((0,0),(0,1)),))
bits,H=J.histories(((K,0),),(F,K))
assert H[F][1] and not H[K][1]
def left(v):return J.reply(H,F,(),v)
def right(v):
    challenge=v if verify(F,v) else ()
    return J.reply(H,K,challenge,())
rows=[left(mark((a,))) for a in (0,1)]
# Explicit exact row dictionary decoded from one transmitted bit. Serialization is
# test tuple encoding of actual machine state history, not original packed Phys.
encrows=[json.dumps(s,separators=(',',':')).encode() for s in rows]
size=max(map(len,encrows));vectors=[tuple((b>>j)&1 for b in (len(data).to_bytes(4,'big')+data+bytes(size-len(data))) for j in reversed(range(8))) for data in encrows]
for bit in (0,1):
    actual=tuple(((1-bit)&a)|(bit&b) for a,b in zip(*vectors))
    assert actual==vectors[bit]
    assert J.passes(rows[bit])==bool(bit)
    assert J.passes(right(mark((bit,))))==(not bool(bit))
# SAT frontier restrictions on disjoint variables, same independently checked old guard.
A=enc((((0,1),),));anchor=mark((1,));assert verify(A,anchor)
X=enc((((0,1),),));Y=enc((((0,0),),))
x=mark((1,));y=mark((0,));assert verify(X,x) and verify(Y,y)
assert J.passes(left(x)) and J.passes(right(y))
assert left(x)[:2]==left(y)[:2] and left(x)!=left(y)
# Checked low-size refutation with EXTRA cross-separator equality.
extra=enc((((0,1),),((1,0),),((0,0),(1,1)),((0,1),(1,0))))
C=Q.A.clauses_int(parse(extra));pi=Q.A.resprove(2,C);assert pi is not None and Q.A.check_er(2,C,pi)
# Without actual separator equality, the independent sides are jointly SAT.
joint=enc((((0,1),),((1,0),)))
assert verify(joint,mark((1,0)))
assert Q.A.resprove(2,Q.A.clauses_int(parse(joint))) is None
# Public actual anchor guard fixes SAME separator row a; pure-side checked proof.
guarded=0;steps=0;rowtruth=0
for a in (0,1):
    anchorA=enc((((0,a),),));assert verify(anchorA,mark((a,)))
    L=enc((((0,1),),((0,a),)));R=enc((((0,0),),((0,a),)))
    for b in (0,1):
        w=mark((b,))
        if verify(L,w):assert b==a and J.passes(left(w));rowtruth+=1
        if verify(R,w):assert b==a and J.passes(right(w));rowtruth+=1
    neg=L if a==0 else R
    pi2=Q.A.resprove(1,Q.A.clauses_int(parse(neg)));assert pi2 is not None and Q.A.check_er(1,Q.A.clauses_int(parse(neg)),pi2)
    steps+=len(pi2);guarded+=1
print(f"fresh actual literal code bits {bits}; full source trajectory runs 4; separator lookup bits reconstructed {len(vectors[0])} from one index bit in 2 rows; genuine SAT frontier pair 1 and true anchor guard 1; local signed-history sections 2; checked EXTRA-equality refutation steps {len(pi)}; joint raw SAT without equality 1; synchronized guard pure-side deletion cases {guarded}, local section controls {rowtruth}, checked proof steps {steps}")
