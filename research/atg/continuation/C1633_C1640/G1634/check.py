from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1634)
def W(n):return list(product((0,1),repeat=n))
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
def E(x,y):return (x|y,x^y)
# Genuine raw signed core x,y with exact sign variables s,t and variable raw tautological tag.
def key(x,y,tag):
    s,t=E(x,y)
    clauses=[tuple((i,1-v) for i,v in enumerate(a)) for a in W(4) if a[2:]!=E(a[0],a[1])]
    clauses += [((0,x),),((2,s),),((3,t),)]
    clauses += [((3,b),(3,1-b)) for b in tag] # literal raw variants, same canonical type
    raw=Nw.encode_formula(clauses);w=(x,y,s,t)
    assert Nw.raw_verify(raw,w)
    return raw,w
def lookup_cell(raw,w):
    # Fixture's actual verified canonical decoder: compare literal whole raw variant
    # against every possible key with public tag list. Here infer from valid witness.
    assert Nw.raw_verify(raw,w) and E(w[0],w[1])==w[2:]
    return (w[0],w[2],w[3]),w[1]
# Finite evaluator control uses deterministic SURROGATE record, not actual native Phys.
def run(S,anchor,token):
    payload=tuple(sorted(S.items()))
    code=(token,payload)
    memo={}
    def reply(b):
        raw,submitted=b
        # Actual key lookup via full independent raw verifier, signed table candidates.
        options=[(x,y,s,t) for (x,s,t),y in sorted(S.items()) if Nw.raw_verify(raw,(x,y,s,t))]
        sign=bool(options);w=options[0] if sign else ()
        rec=(code,raw,sign) # explicit test control, not claim of original packed native history
        value=(rec,w)
        assert b not in memo or memo[b]==value
        memo[b]=value
        return value
    tag=(len(S)%2,anchor[0],token)
    b0=key(anchor[0],anchor[1],tag)
    o=reply(b0) # opaque term
    # independently equal complete argument; repeated syntactic call must exact match
    b1=(tuple(b0[0]),tuple(b0[1]));r1=reply(b1);assert r1==o
    # second query reads whole current code summary and opaque actual chosen reply sign
    b2=key(anchor[1]^(len(S)%2),int(o[0][-1])^anchor[0],tag+(int(o[0][-1]),))
    r2=reply(b2)
    r3=reply((tuple(b2[0]),tuple(b2[1]))) # retained duplicate
    assert r2==r3
    # Unretained opaque invalid submitted occurrence with same raw key, different full pair.
    bogus=reply((b2[0],()))
    assert bogus[0]==r2[0] # same raw deterministic solver/history, not required same argument
    # Test all retained actual Q (surrogate physical sign + genuine Val only).
    ret=[(b1,r1),(b2,r2),(b2,r3)]
    failed=[]
    for (raw,challenge),(record,w) in ret:
        ok=Nw.raw_verify(raw,w) if record[-1] else not Nw.raw_verify(raw,challenge)
        if not ok:failed.append((raw,challenge))
    assert all(r[0][0]==code for _,r in ret)
    return failed,ret,code
cases=iterations=updates=aliases=rawchecks=done=0
for _ in range(120):
    anchor=rng.choice(W(2));token=rng.randrange(2)
    S={};last=None
    # The anchor here is a genuine marked tautological 2-bit formula witness.
    A=Nw.encode_formula([((0,0),(0,1)),((1,0),(1,1))])
    assert Nw.raw_verify(A,anchor)
    # There are at most 2 boundary * 4 sign cells, even if some unrealizable.
    M=8
    for k in range(M+1):
        failed,ret,code=run(S,anchor,token);iterations+=1;aliases+=2;rawchecks+=len(ret)
        if last is not None:assert code!=last
        if not failed:
            done+=1
            assert all(r[0][-1] and Nw.raw_verify(b[0],r[1]) for b,r in ret)
            break
        raw,w=failed[0];old=len(S);cell,local=lookup_cell(raw,w)
        S.setdefault(cell,local)
        assert len(S)>old and len(S)<=M;updates+=1;last=code
    else:raise AssertionError("counter exceeded")
    cases+=1
print(f"joint evaluator cases {cases}; complete iterations {iterations}; strict signed updates {updates}; repeated complete-pair checks {aliases}; retained genuine raw Q sign/witness controls {rawchecks}; all-pass outputs {done}")
