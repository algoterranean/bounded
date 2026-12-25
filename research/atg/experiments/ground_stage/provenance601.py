"""Independent syntactic provenance checker for E597 ground-stage manifests.

A reviewed universal schema is a necessary external input, not something an
untrusted record can authorize. This code checks exact syntax/substitution
against such an input; it does not recognize PV theorems by hash or truth.
"""
import json
import hashlib
from pathlib import Path

class Invalid(ValueError):
    pass

def require(cond, msg):
    if not cond:
        raise Invalid(msg)

def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

def digest(x):
    return hashlib.sha256(canonical(x).encode()).hexdigest()

def term(t, sig, variables=None, fresh="c"):
    require(isinstance(t, dict), "term must be an object")
    keys=set(t)
    if keys=={"var"}:
        require(variables is not None and t["var"] in variables, "undeclared or ground variable")
    elif keys=={"const"}:
        a=t["const"]
        require(isinstance(a,str) and (a in sig["const"] or a==fresh), "unknown constant")
        require(variables is None or a!=fresh, "fresh generator in universal schema")
    elif keys=={"fun","args"}:
        f,args=t["fun"],t["args"]
        require(isinstance(f,str) and f in sig["fun"], "unknown function")
        require(isinstance(args,list) and len(args)==sig["fun"][f], "function arity")
        for a in args: term(a,sig,variables,fresh)
    else: raise Invalid(f"bad term shape: {t!r}")

def formula(f,sig,variables=None,fresh="c"):
    require(isinstance(f,dict),"formula must be object")
    k=set(f)
    if k=={"eq"}:
        a=f["eq"]; require(isinstance(a,list) and len(a)==2,"equality arity")
        for x in a: term(x,sig,variables,fresh)
    elif k=={"rel","args"}:
        r,args=f["rel"],f["args"]
        require(isinstance(r,str) and r in sig["rel"],"unknown relation")
        require(isinstance(args,list) and len(args)==sig["rel"][r],"relation arity")
        for t in args: term(t,sig,variables,fresh)
    elif k=={"bool"}:
        require(type(f["bool"]) is bool,"non-Boolean truth constant")
    elif k=={"not"}: formula(f["not"],sig,variables,fresh)
    elif len(k)==1 and next(iter(k)) in ("and","or","implies","iff"):
        op=next(iter(k)); a=f[op]
        require(isinstance(a,list),"connective operand list")
        if op in ("implies","iff"): require(len(a)==2,"binary connective arity")
        for x in a: formula(x,sig,variables,fresh)
    else: raise Invalid(f"bad formula shape: {f!r}")

def substitute(x, sigma):
    """Free ground substitution; the grammar has no binders."""
    if isinstance(x,list): return [substitute(t,sigma) for t in x]
    if not isinstance(x,dict): return x
    if set(x)=={"var"}:
        require(x["var"] in sigma,"missing substitution")
        return sigma[x["var"]]
    return {k:substitute(v,sigma) for k,v in x.items()}

def check_sig(sig, fresh):
    require(set(sig)=={"const","fun","rel"},"signature fields")
    require(isinstance(sig["const"],list),"constant list")
    require(all(isinstance(c,str) for c in sig["const"]),"constant names")
    require(len(set(sig["const"]))==len(sig["const"]),"duplicate constants")
    for k in ("fun","rel"):
        require(isinstance(sig[k],dict),"arity map")
        require(all(isinstance(x,str) and type(n) is int and n>=0 for x,n in sig[k].items()),"bad arity")
    require(fresh not in sig["const"] and fresh not in sig["fun"] and fresh not in sig["rel"],"c must be fresh")
    require(not set(sig["const"])&set(sig["fun"]),"duplicate function symbol")
    require(not set(sig["const"])&set(sig["rel"]) and not set(sig["fun"])&set(sig["rel"]),"duplicate relation symbol")

def check(manifest,basis,*,syntax_only=False):
    """basis independently designated by reviewer, never from manifest.
    Each schema has kind, vars, formula and source citation. Type templates
    use z instantiated exactly to fresh c; exclusion additionally uses t.
    """
    require(manifest["schema"]=="pv-ground-stage-v1","manifest version")
    require(basis["schema"]=="pv-ground-provenance-v1","basis version")
    sig=basis["signature"];fresh=basis.get("fresh","c");check_sig(sig,fresh)
    schemas=basis["schemas"]
    for key,sch in schemas.items():
        require(sch["kind"] in ("pv_instance","type_valid","type_exclusion"),"basis schema kind")
        require(isinstance(sch.get("source"),str) and bool(sch["source"]),"basis citation required")
        vs=sch["vars"]
        require(isinstance(vs,list) and all(isinstance(v,str) for v in vs) and len(set(vs))==len(vs),"schema variable list")
        formula(sch["formula"],sig,set(vs),fresh)
        if sch["kind"]=="type_valid": require(set(vs)=={"z"},"valid template vars")
        if sch["kind"]=="type_exclusion": require(set(vs)=={"z","t"},"exclusion template vars")
    ids=set(); counts={k:0 for k in ("pv_instance","type_valid","type_exclusion")}
    statuses={"reviewed":0,"conditional":0}
    for r in manifest["records"]:
        rid=r["id"];require(isinstance(rid,str) and rid not in ids,"record identifiers")
        ids.add(rid)
        kind=r["kind"];require(kind in counts,"record kind")
        formula(r["formula"],sig,None,fresh)
        p=r["provenance"]
        status=p.get("status")
        require(status in statuses,"invalid status")
        require(syntax_only or status=="reviewed","record not reviewed")
        statuses[status]+=1
        key=p.get("schema_id");require(key in schemas,"missing independent schema review")
        sch=schemas[key]
        require(sch["kind"]==kind,"schema/record kind mismatch")
        sigma=p.get("substitution")
        require(isinstance(sigma,dict) and set(sigma)==set(sch["vars"]),"wrong substitution domain")
        for t in sigma.values(): term(t,sig,None,fresh)
        if kind!="pv_instance":
            require(sigma["z"]=={"const":fresh},"bad-type generator not identical")
        require(substitute(sch["formula"],sigma)==r["formula"],"not the exact schema instance")
        if "schema_sha256" in p:
            require(p["schema_sha256"]==digest(sch),"schema digest mismatch")
        counts[kind]+=1
    return {"records":len(ids),"by_kind":counts,"statuses":statuses,"syntax_only":syntax_only,"basis_sha256":digest(basis)}

if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest",type=Path)
    parser.add_argument("reviewed_basis",type=Path)
    args=parser.parse_args()
    try:
        print(json.dumps(check(json.loads(args.manifest.read_text()),
                               json.loads(args.reviewed_basis.read_text())),sort_keys=True))
    except (Invalid,KeyError,TypeError) as e:
        parser.exit(1,f"FAILED: {e}\n")
