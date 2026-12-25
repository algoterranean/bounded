"""Finite checker for actual Jeřábek 2006 Def.2.2 symbol formation.

Produces genuine term-definition / guarded bounded-recursion *schema* matrices.
No unguarded step, no arbitrary logical formula, no proof approval by digest.
Full PV first-order proof / universal-theorem enumeration remains separate.
"""
import json,hashlib,sys,argparse
from pathlib import Path

SOURCE="Emil Jeřábek, The strength of sharply bounded induction (2006), Definition 2.2, p.3: PV1 function formation and the associated defining axioms."
CIT="https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=3"
BASE_CONST={"0"}; BASE_FUN={"S":1,"add":2,"mul":2,"msp":2,"len":1,"smash":2}
BASE_REL={"le":2}
def const(n):return {"const":n}
def var(n):return {"var":n}
def fn(n,*xs):return {"fun":n,"args":list(xs)} if xs else const(n)
def eq(a,b):return {"eq":[a,b]}
def le(a,b):return {"rel":"le","args":[a,b]}
def neg(q):return {"not":q}
def imp(a,b):return {"implies":[a,b]}
def AND(*a):return {"and":list(a)}
ZERO=const("0");ONE=fn("S",ZERO);TWO=fn("S",ONE)
def canonical(q):return json.dumps(q,sort_keys=True,separators=(",",":"),ensure_ascii=False)
def digest(q):return hashlib.sha256(canonical(q).encode()).hexdigest()
def require(ok,msg):
    if not ok:raise ValueError(msg)
def nameset(ps):
    require(isinstance(ps,list) and all(isinstance(x,str) and x for x in ps),"bad parameter list")
    require(len(ps)==len(set(ps)),"duplicate parameter")
    return set(ps)
def term_check(t,params,sig,allow_c=False):
    require(isinstance(t,dict),"term not object")
    if set(t)=={"var"}:
        require(t["var"] in params,"unbound variable")
    elif set(t)=={"const"}:
        require(t["const"] in sig["const"] or (allow_c and t["const"]=="c"),"undeclared constant (c barred in definitions)")
    elif set(t)=={"fun","args"}:
        require(t["fun"] in sig["fun"] and isinstance(t["args"],list),"undeclared/forward function")
        require(len(t["args"])==sig["fun"][t["fun"]],"wrong function arity")
        for a in t["args"]:term_check(a,params,sig,allow_c)
    else:raise ValueError("nonterm/opaque AST")
def subst(t,s):
    if isinstance(t,list):return [subst(a,s) for a in t]
    if not isinstance(t,dict):return t
    if set(t)=={"var"}:return s[t["var"]]
    return {k:subst(v,s) for k,v in t.items()}

def formation(lib):
    require(set(lib)=={"schema","symbols"} and lib["schema"]=="pv-formation-604-v1","bad library schema")
    require(isinstance(lib["symbols"],list),"symbols not list")
    sig={"const":sorted(BASE_CONST),"fun":dict(BASE_FUN),"rel":dict(BASE_REL)}
    codes={n:"base:"+n for n in BASE_CONST|set(BASE_FUN)}
    schemas={};form_ids={}
    def arity(n):
        require(n in sig["fun"] or n in sig["const"],"unknown constituent")
        return sig["fun"].get(n,0)
    def structural(t,ix):
        if "var" in t:return ["arg",ix[t["var"]]]
        if "const" in t:return ["sym",codes[t["const"]],[]]
        return ["sym",codes[t["fun"]],[structural(a,ix) for a in t["args"]]]
    def add_schema(n,suffix,ps,formula,typ):
        key="J06.formation."+n+"."+suffix
        schemas[key]={"kind":"pv_instance","vars":ps,"formula":formula,"source":SOURCE,"citation":CIT,"formation_code":codes[n],"def2_2_schema":typ}
    for d in lib["symbols"]:
        require(isinstance(d,dict),"declaration not object")
        n=d.get("name");kind=d.get("kind")
        require(isinstance(n,str) and bool(n) and n not in codes and n!="c" and n not in BASE_REL,"duplicate/conflated/reserved name")
        ps=d.get("params");P=nameset(ps);xs=[var(x) for x in ps];a=len(ps)
        if kind=="term":
            require(set(d)=={"name","kind","params","body"},"unexpected term declaration fields")
            term_check(d["body"],P,sig)
            code=digest(["term",a,structural(d["body"],{p:i for i,p in enumerate(ps)})])
            nargs=a
        elif kind=="rec":
            require(set(d)=={"name","kind","params","g","h0","h1","bound"},"unexpected rec declaration fields")
            require("y" not in P and "z" not in P,"reserved recursion variable y/z")
            for key,expected in [("g",a),("h0",a+2),("h1",a+2),("bound",a+1)]:
                require(isinstance(d[key],str) and arity(d[key])==expected,"constituent arity mismatch")
            code=digest(["rec",a]+[codes[d[k]] for k in ("g","h0","h1","bound")])
            nargs=a+1
        else:raise ValueError("unknown formation rule")
        require(code not in form_ids,"duplicate structural formation; use existing symbol rather than fresh alias")
        codes[n]=code;form_ids[code]=n
        if nargs:sig["fun"][n]=nargs
        else:sig["const"].append(n)
        if kind=="term":
            add_schema(n,"def",ps,eq(fn(n,*xs),d["body"]),"term_definition")
        else:
            y=var("y");ge=fn(d["g"],*xs); fy=fn(n,*xs,y); by=fn(d["bound"],*xs,y)
            add_schema(n,"bound",ps+["y"],le(fy,by),"rec_bound")
            add_schema(n,"base",ps,imp(le(ge,fn(d["bound"],*xs,ZERO)),eq(fn(n,*xs,ZERO),ge)),"rec_base_guarded")
            e=fn("mul",TWO,y);o=fn("S",e)
            h0=fn(d["h0"],*xs,y,fy);h1=fn(d["h1"],*xs,y,fy)
            add_schema(n,"even",ps+["y"],imp(AND(neg(eq(y,ZERO)),le(h0,fn(d["bound"],*xs,e))),eq(fn(n,*xs,e),h0)),"rec_even_guarded")
            add_schema(n,"odd",ps+["y"],imp(le(h1,fn(d["bound"],*xs,o)),eq(fn(n,*xs,o),h1)),"rec_odd_guarded")
    return {"schema":"pv-ground-provenance-v1","signature":{**sig,"const":sorted(sig["const"])},"schemas":schemas,"formation_codes":codes}

def ground(lib,requests):
    basis=formation(lib);sig=basis["signature"];records=[];ids=set()
    for r in requests:
        require(set(r)=={"id","schema_id","substitution"},"bad ground request")
        require(isinstance(r["id"],str) and r["id"] not in ids,"duplicate id")
        ids.add(r["id"])
        require(r["schema_id"] in basis["schemas"],"unknown formation schema")
        sc=basis["schemas"][r["schema_id"]];s=r["substitution"]
        require(isinstance(s,dict) and set(s)==set(sc["vars"]),"bad substitution domain")
        for t in s.values():term_check(t,set(),sig,allow_c=True)
        records.append({"id":r["id"],"kind":"pv_instance","formula":subst(sc["formula"],s),"provenance":{"source":SOURCE,"citation":CIT,"status":"reviewed","schema_id":r["schema_id"],"substitution":s,"formation_code":sc["formation_code"],"scope":"literal Def2.2 axiom via checked finite symbol formation; not arbitrary theorem or unguarded recurrence"}})
    # c is intentionally barred in the source signature; the encoding backend
    # adds it as fresh constant, and independent provenance checks it separately.
    return basis,{"schema":"pv-ground-stage-v1","records":records}

def helper_library():
    return {"schema":"pv-formation-604-v1","symbols":[
      {"name":"G604","kind":"term","params":["x"],"body":ZERO},
      {"name":"H0604","kind":"term","params":["x","y","z"],"body":ZERO},
      {"name":"H1604","kind":"term","params":["x","y","z"],"body":ONE},
      {"name":"B604","kind":"term","params":["x","y"],"body":ONE},
      {"name":"LSBRec604","kind":"rec","params":["x"],"g":"G604","h0":"H0604","h1":"H1604","bound":"B604"},
      {"name":"Bit598","kind":"term","params":["x","i"],"body":fn("LSBRec604",ZERO,fn("msp",var("x"),var("i")))}
    ]}
def bit_requests(x,i,prefix="L604.bit"):
    """Actual Def2.2 records for Bit598(x,i), enough local rec/term guard premises.
    msp parity-law and actual base arithmetic/order instances added separately."""
    z=fn("msp",x,i);u=fn("msp",x,fn("S",i));e=fn("mul",TWO,u);o=fn("S",e);fu=fn("LSBRec604",ZERO,u)
    def row(suffix,n,r,s):return {"id":prefix+"."+suffix,"schema_id":"J06.formation."+n+"."+r,"substitution":s}
    return [
      row("compose","Bit598","def",{"x":x,"i":i}),
      row("bound-z","LSBRec604","bound",{"x":ZERO,"y":z}),
      row("bound-z-def","B604","def",{"x":ZERO,"y":z}),
      row("base","LSBRec604","base",{"x":ZERO}),
      row("base-g","G604","def",{"x":ZERO}),
      row("base-b","B604","def",{"x":ZERO,"y":ZERO}),
      row("even","LSBRec604","even",{"x":ZERO,"y":u}),
      row("even-h","H0604","def",{"x":ZERO,"y":u,"z":fu}),
      row("even-b","B604","def",{"x":ZERO,"y":e}),
      row("odd","LSBRec604","odd",{"x":ZERO,"y":u}),
      row("odd-h","H1604","def",{"x":ZERO,"y":u,"z":fu}),
      row("odd-b","B604","def",{"x":ZERO,"y":o}),
      row("bound-u","LSBRec604","bound",{"x":ZERO,"y":u}),
      row("bound-u-def","B604","def",{"x":ZERO,"y":u})
    ]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--library");p.add_argument("--requests");p.add_argument("--basis-out");p.add_argument("--manifest-out");p.add_argument("--demo",action="store_true")
    a=p.parse_args()
    lib=helper_library() if a.demo else json.loads(Path(a.library).read_text())
    req=bit_requests(const("c"),const("0")) if a.demo else json.loads(Path(a.requests).read_text())
    basis,manifest=ground(lib,req)
    if a.basis_out:Path(a.basis_out).write_text(json.dumps(basis,indent=2,sort_keys=True)+"\n")
    if a.manifest_out:Path(a.manifest_out).write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
    print("L604 checked",len(lib["symbols"]),"formation declarations",len(basis["schemas"]),"genuine schema matrices",len(manifest["records"]),"ground instances; no automatic unguarded recurrence")
