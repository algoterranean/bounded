"""Independent review of the 12 real J06 base schemas and attack regressions.
Uses source transcription basis601, never record's self-declared schema AST.
"""
from copy import deepcopy
from pathlib import Path
import json
import basis601, provenance601, make_arithmetic596

basis=basis601.basis()
assert len(basis["schemas"])==12
for name,vs,f,sigma in make_arithmetic596.BASIC:
    assert basis["schemas"][name]["vars"]==vs
    assert basis["schemas"][name]["formula"]==f
# Use known source-substitution pairs from L596, write manifest only as a
# fixture for the independent checker if the final L596 file is not present.
fixture={"schema":"pv-ground-stage-v1","records":[
    {"id":name,"kind":"pv_instance","formula":provenance601.substitute(f,sigma),
     "provenance":{"status":"reviewed","schema_id":name,"substitution":sigma}}
    for name,vs,f,sigma in make_arithmetic596.BASIC]}
print("Independent schemas:",provenance601.check(fixture,basis))

def reject(name,mutator):
    m=deepcopy(fixture); b=deepcopy(basis)
    mutator(m,b)
    try: provenance601.check(m,b)
    except (provenance601.Invalid,KeyError,TypeError): print("REJECT",name)
    else: raise AssertionError("accepted "+name)
reject("formula changed under same substitution",
       lambda m,b:m["records"][0].update(formula={"bool":True}))
reject("wrong substituted value",
       lambda m,b:m["records"][0]["provenance"]["substitution"].update(x={"const":"0"}))
reject("free variable in ground formula",
       lambda m,b:m["records"][0].update(formula={"eq":[{"var":"y"},{"var":"y"}]}))
reject("unregistered symbol",lambda m,b:m["records"][0].update(formula={"rel":"magic","args":[]}))
reject("wrong arity",lambda m,b:m["records"][0].update(formula={"rel":"le","args":[]}))
reject("review status self-conditional",
       lambda m,b:m["records"][0]["provenance"].update(status="conditional"))
reject("unknown schema id",
       lambda m,b:m["records"][0]["provenance"].update(schema_id="claimed_true"))
reject("kind confused",lambda m,b:m["records"][0].update(kind="type_exclusion"))
reject("fresh generator installed in source signature",lambda m,b:b["signature"]["const"].append("c"))
reject("fresh generator slipped into reviewed universal schema",
       lambda m,b:b["schemas"]["J06.basic.add0"].update(formula={"eq":[{"const":"c"},{"const":"c"}]}))

# Audit the final delivered manifest, if available, against independent source.
# Different source-id field names require explicit normalization, never a
# substitute invented by the checker.
p=Path(__file__).parent/"arithmetic596.json"
if p.exists():
    m=json.loads(p.read_text())
    print("Delivered L596 manifest:",provenance601.check(m,basis))

# Proposed native records: validate syntax/substitution only, NEVER authenticate.
p=Path(__file__).parent/"native598.json"
if p.exists():
    m=json.loads(p.read_text())
    b=json.loads(p.with_name("native598_proposed_basis.json").read_text())
    assert all(r["provenance"]["status"]=="conditional" for r in m["records"])
    try: provenance601.check(m,b)
    except provenance601.Invalid as e: print("Strict native gate BLOCKED:",e)
    else: raise AssertionError("conditional records passed strict gate")
    print("Proposed R598 syntax-only:",provenance601.check(m,b,syntax_only=True))
    c={"const":"c"}
    ty={r["kind"]:r["formula"] for r in m["records"] if r["kind"]!="pv_instance"}
    assert ty=={"type_valid":{"rel":"Valid","args":[c]},
                "type_exclusion":{"not":{"rel":"Wrun","args":[c,{"fun":"T598","args":[c]}]}}}
    fn=p.with_name("d600_native_fragment.json")
    if fn.exists():
        d=json.loads(fn.read_text())
        assert all(r["provenance"]["status"]=="conditional" for r in d["records"])
        for r in d["records"]: provenance601.formula(r["formula"],b["signature"])
        print("D600 formula syntax-only",len(d["records"]),"conditional records; no source templates supplied")
