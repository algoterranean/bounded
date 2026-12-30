"""Actual native literal trie component; reduced joint verifier fixture.
Not proof of general object-PV compiler or computational hardness."""
from pathlib import Path
from itertools import product
import importlib.util,sys,contextlib,io
p=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("core1643",p)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(Q)
enc,parse,mark,verify=Q.enc,Q.parse,Q.mark,Q.verify
fixtures=[
    (((0,1),),),
    (((0,0),(1,1)),((0,1),(1,0))),
    (((0,1),(1,1)),((0,0),(1,1))),
    (((0,0),(0,1)),),
]
cells=raws=runs=bits=oneleaf=proofs=0
for Fcl in fixtures:
    F=enc(Fcl);K=enc(tuple(parse(F))+(((0,0),(0,1)),))
    assert K!=F and Q.width(parse(K))==Q.width(parse(F))
    E,run,q=Q.literal_lookup(((K,0),)); bits+=len(E)
    sf,tf=run(F);sk,tk=run(K);runs+=2
    assert sf and not sk
    width=Q.width(parse(F))
    # Choose an actual invalid marked tuple: malformed empty candidate.
    invalid=()
    assert not verify(F,invalid) and not verify(K,invalid)
    good=bad=0
    for v in [mark(w) for w in product((0,1),repeat=width)]+[invalid]:
        valid=verify(F,v)
        challenge=v if valid else invalid
        assert verify(K,challenge)==valid
        q1=sf and valid # separate native YES witness v
        q2=(not sk) and not verify(K,challenge)
        assert not(q1 and q2)
        good+=q1;bad+=q2;cells+=1
    assert good and bad
    oneleaf+=2
    # The reduced joint gate projection is exactly t AND not t.
    J=enc((((0,1),),((0,0),)))
    C=Q.A.clauses_int(parse(J));pi=Q.A.resprove(1,C)
    assert pi is not None and Q.A.check_er(1,C,pi)
    proofs+=1;raws+=1
print('actual F/K native fixtures',raws,'literal code bits',bits,'physical runs',runs,'marked/opaque cases',cells,'satisfiable one-leaf deletions',oneleaf,'reduced shared-gate checked proofs',proofs)
