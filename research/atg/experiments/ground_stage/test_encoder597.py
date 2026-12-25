"""Encoder correctness controls. All synthetic records explicitly conditional;
not evidence for actual PV axioms or stage satisfiability."""
from itertools import product
from encoder597 import *

def rec(i,f,kind="pv_instance",**p):
    return {"id":i,"kind":kind,"formula":f,"provenance":{"source":"synthetic encoder test only","citation":"test_encoder597.py","status":"conditional",**p}}
def manifest(rs):return {"schema":SCHEMA,"records":rs}
def registry(rs):return {"schema":REVIEW,"entries":[{"id":r["id"],"record_sha256":digest(r),"status":r["provenance"]["status"],"reviewer":"synthetic test registration","note":"not an authenticated PV theorem"} for r in rs]}
def check_reject(fn):
    try:fn()
    except ValueError:return
    raise AssertionError("expected rejection")
def evalform(f,E,R):
    if "eq" in f:return E[tuple(sorted(map(canon,f["eq"])))]
    if "rel" in f:return R[canon(f)]
    if "bool" in f:return f["bool"]
    if "not" in f:return not evalform(f["not"],E,R)
    op=next(iter(f));xs=[evalform(g,E,R) for g in f[op]]
    return all(xs) if op=="and" else any(xs) if op=="or" else (not xs[0] or xs[1]) if op=="implies" else xs[0]==xs[1]
def holds(c,values):return any(values[abs(x)]==(x>0) for x in c["lits"])
def valuation(s,termvals,relmap):
    E={tuple(sorted(map(canon,v["terms"]))):termvals[canon(v["terms"][0])]==termvals[canon(v["terms"][1])]
       for v in s["variables"] if v["kind"]=="equality"}
    vals={}
    for v in s["variables"]:
        if v["kind"]=="equality":vals[v["id"]]=E[tuple(sorted(map(canon,v["terms"])))]
        elif v["kind"]=="relation":vals[v["id"]]=relmap[canon(v["formula"])]
        else:vals[v["id"]]=evalform(v["formula"],E,relmap)
    return vals
a={"const":"a"};b={"const":"b"};fa={"fun":"f","args":[a]};fb={"fun":"f","args":[b]}
A={"rel":"P","args":[a]};B={"rel":"P","args":[b]}
forms=[{"bool":False},{"bool":True},{"not":A},{"and":[]},{"or":[]},{"and":[A,B]},{"or":[A,B]},
       {"implies":[A,B]},{"iff":[A,B]},{"eq":[fa,fb]},{"eq":[a,b]}]
rs=[rec(str(i),f) for i,f in enumerate(forms)]
s=encode(manifest(rs),registry(rs),allow_conditional=True)
checked=0
# Enumerate arbitrary data labels and predicate bits; confirm structural
# clauses exactly characterize function/relation consistency. Gates always true.
for av,bv,fav,fbv,pa,pb in product(range(2),repeat=6):
    tv={canon(t):0 for t in s["terms"]}
    for t,v in [(a,av),(b,bv),(fa,fav),(fb,fbv)]:tv[canon(t)]=v
    rm={canon(A):bool(pa),canon(B):bool(pb)}
    vals=valuation(s,tv,rm)
    structural=[c for c in s["clauses"] if c["provenance"]["kind"]!="root"]
    assert all(holds(c,vals) for c in structural)==(av!=bv or (fav==fbv and pa==pb))
    for c in s["clauses"]:
        if c["provenance"]["kind"]=="definition":assert holds(c,vals)
    checked+=1
# stable append, exact old keys and IDs
p=encode(manifest(rs[:5]),registry(rs[:5]),allow_conditional=True)
q=encode(manifest(rs),registry(rs),previous=p,allow_conditional=True)
assert q["variables"][:len(p["variables"])]==p["variables"]
assert q["clauses"][:len(p["clauses"])]==p["clauses"]
check_reject(lambda:encode(manifest(rs),registry(rs)))
bad=registry(rs);bad["entries"][0]["record_sha256"]="wrong"
check_reject(lambda:encode(manifest(rs),bad,allow_conditional=True))
badrs=[rec("bad",{"rel":"Wrong","args":[C]},kind="type_valid")]
check_reject(lambda:encode(manifest(badrs),registry(badrs),allow_conditional=True))
badrs=[rec("bad",{"eq":[a,b]},schema_formula={"eq":[{"var":"x"},{"var":"x"}]},substitution={"x":a})]
check_reject(lambda:encode(manifest(badrs),registry(badrs),allow_conditional=True))
badrs=[rec("bad",{"eq":[{"var":"x"},a]})]
check_reject(lambda:encode(manifest(badrs),registry(badrs),allow_conditional=True))
badrs=[rec("bad",{"eq":[fa,{"fun":"f","args":[a,b]}]})]
check_reject(lambda:encode(manifest(badrs),registry(badrs),allow_conditional=True))
check_reject(lambda:encode(manifest(rs[::-1]),registry(rs),previous=p,allow_conditional=True))
print("synthetic valuation checks",checked,"prefix stability passed; 7 rejection tests passed")
