#!/usr/bin/env python3
"""Literal finite PV ground-stage encoder. Authentication is EXTERNAL.

Reviewed registry = explicit record-hash attestation, not a PV proof checker.
Conditional records require --allow-conditional and label the output conditional.
No term is evaluated as an ordinary number/string, including c.

Usage:
  python encoder597.py digests manifest.json
  python encoder597.py encode manifest.json --registry reviews.json --out stage_dir
       [--allow-conditional] [--previous previous_dir/stage.json]
"""
from __future__ import annotations
import argparse, hashlib, itertools, json
from pathlib import Path

SCHEMA = "pv-ground-stage-v1"
REVIEW = "pv-ground-review-v1"
OUTPUT = "pv-ground-cnf-v1"

def require(b, msg):
    if not b:
        raise ValueError(msg)

def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)

def digest(x):
    return hashlib.sha256(canon(x).encode("utf-8")).hexdigest()

def read(path):
    # Duplicate keys are ambiguous and could silently change authenticated AST.
    def pairs(items):
        d={}
        for k,v in items:
            require(k not in d, f"duplicate JSON key {k!r} in {path}")
            d[k]=v
        return d
    return json.loads(Path(path).read_text(), object_pairs_hook=pairs,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(f"invalid JSON number {x}")))

def write(path, x):
    Path(path).write_text(json.dumps(x, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False)+"\n")

def symbol(s):
    require(isinstance(s,str) and s.strip() and not any(ord(c)<32 for c in s), f"bad symbol {s!r}")
    return s

def arr(x, n=None):
    require(isinstance(x,list) and (n is None or len(x)==n), f"bad argument list {x!r}")
    return x

def term(t, schema=False):
    require(isinstance(t,dict), f"bad term {t!r}")
    if set(t)=={"const"}:
        symbol(t["const"])
    elif set(t)=={"fun","args"}:
        symbol(t["fun"])
        require(len(arr(t["args"]))>0, "use const for nullary functions")
        for u in t["args"]: term(u,schema)
    elif schema and set(t)=={"var"}:
        symbol(t["var"])
    else: raise ValueError(f"bad or nonground term {t!r}")
    return t

def formula(f,schema=False):
    require(isinstance(f,dict),f"bad formula {f!r}")
    k=set(f)
    if k=={"eq"}:
        for t in arr(f["eq"],2): term(t,schema)
    elif k=={"rel","args"}:
        symbol(f["rel"])
        for t in arr(f["args"]): term(t,schema)
    elif k=={"bool"}:
        require(type(f["bool"]) is bool, "bool requires actual Boolean")
    elif k=={"not"}: formula(f["not"],schema)
    elif len(k)==1 and next(iter(k)) in ("and","or","implies","iff"):
        op=next(iter(k))
        for g in arr(f[op],2 if op in ("implies","iff") else None): formula(g,schema)
    else: raise ValueError(f"unsupported formula {f!r}")
    return f

def subst(ast, mapping, used):
    if isinstance(ast,dict):
        if set(ast)=={"var"}:
            key=ast["var"]
            require(key in mapping, f"missing substitution for {key}")
            used.add(key)
            return mapping[key]
        # Generic immutable recursion; schema AST already validated so vars
        # occur only at term positions.
        return {k:subst(v,mapping,used) for k,v in ast.items()}
    if isinstance(ast,list): return [subst(v,mapping,used) for v in ast]
    return ast

C={"const":"c"}
ZERO={"const":"0"}
def valid_type(f):
    return f=={"rel":"Valid","args":[C]}
def exclusion_type(f):
    return set(f)=={"not"} and isinstance(f["not"],dict) and set(f["not"])=={"rel","args"} and f["not"]["rel"]=="Wrun" and len(f["not"]["args"])==2 and f["not"]["args"][0]==C

def validate_manifest(m,bases=None):
    bases=bases or {}
    require(isinstance(m,dict) and m.get("schema")==SCHEMA, "unsupported manifest schema")
    rs=arr(m.get("records"))
    ids=set()
    for r in rs:
        require(isinstance(r,dict) and set(r)=={"id","kind","formula","provenance"}, "record fields must be id,kind,formula,provenance")
        i=symbol(r["id"]); require(i not in ids,f"duplicate record {i}");ids.add(i)
        k=r["kind"]; require(k in ("pv_instance","type_valid","type_exclusion"), f"unsupported kind {k}")
        f=formula(r["formula"])
        p=r["provenance"]
        require(isinstance(p,dict) and p.get("status") in ("reviewed","conditional"), f"missing review status for {i}")
        for key in ("source","citation"): symbol(p.get(key))
        if k=="type_valid":require(valid_type(f),f"wrong original Valid(c) type shape {i}")
        if k=="type_exclusion":require(exclusion_type(f),f"wrong original not Wrun(c,t) type shape {i}")
        if k=="pv_instance":
            # The fresh generator c cannot occur literally in a universal
            # source schema; only the substitution may introduce it.
            if "schema_formula" in p or "substitution" in p or "schema_id" in p:
                require("substitution" in p, f"missing substitution {i}")
                if "schema_formula" in p:
                    src=p["schema_formula"]
                elif p.get("schema_id") in bases:
                    src=bases[p["schema_id"]]["formula"]
                else:
                    raise ValueError(f"missing external schema basis {p.get('schema_id')} for {i}; pass --basis")
                source=formula(src,True)
                def fresh(x):
                    if isinstance(x,dict):
                        if x==C:return False
                        return all(fresh(v) for v in x.values())
                    if isinstance(x,list):return all(fresh(v) for v in x)
                    return True
                require(fresh(source),f"fresh c in universal source {i}")
                mp=p["substitution"]; require(isinstance(mp,dict),"substitution must be object")
                for x,t in mp.items():symbol(x);term(t)
                used=set()
                require(subst(source,mp,used)==f,f"literal substitution mismatch {i}")
                require(used==set(mp),f"unused substitution {i}")
    return rs

def validate_registry(rs,reg,allow):
    require(isinstance(reg,dict) and reg.get("schema")==REVIEW,"unsupported review registry")
    entries={}
    for e in arr(reg.get("entries")):
        require(isinstance(e,dict),"bad registry entry")
        i=symbol(e.get("id"));require(i not in entries,f"duplicate registry id {i}")
        entries[i]=e
    for r in rs:
        i=r["id"];require(i in entries,f"unreviewed/unregistered record {i}")
        e=entries[i];require(e.get("record_sha256")==digest(r),f"record hash mismatch {i}")
        st=r["provenance"]["status"];require(e.get("status")==st,f"review status mismatch {i}")
        symbol(e.get("reviewer"));symbol(e.get("note"))
        require(st=="reviewed" or allow,f"conditional record {i}; use --allow-conditional (not authenticated)")
    return "conditional" if any(r["provenance"]["status"]=="conditional" for r in rs) else "externally_reviewed"

class Encoder:
    def __init__(self,rs,previous=None):
        self.rs=rs; self.terms={};self.relations={};self.farity={};self.rarity={}
        self.variables={};self.clauses={};self.prevvars={};self.prevclauses={}
        if previous is not None:
            require(previous.get("schema")==OUTPUT,"invalid previous schema")
            old=previous["records"]
            require(old==[{"id":r["id"],"sha256":digest(r)} for r in rs[:len(old)]],
                    "previous stage is not an exact manifest record prefix")
            self.prevvars=self.load_old(previous["variables"],"variable")
            self.prevclauses=self.load_old(previous["clauses"],"clause")
        self.nextvar=len(self.prevvars)+1;self.nextclause=len(self.prevclauses)+1

    @staticmethod
    def load_old(rows,what):
        require([x["id"] for x in rows]==list(range(1,len(rows)+1)),f"noncontiguous prior {what} ids")
        out={x["key"]:x for x in rows}
        require(len(out)==len(rows),f"duplicate prior {what} key")
        return out

    def remember_term(self,t):
        k=canon(t)
        if k in self.terms:return
        if "const" in t: name=t["const"];args=[]
        else: name=t["fun"];args=t["args"]
        for u in args:self.remember_term(u)
        require(name not in self.farity or self.farity[name]==len(args), f"inconsistent function arity {name}")
        self.farity[name]=len(args);self.terms[k]=t

    def collect(self,f):
        if "eq" in f:
            for t in f["eq"]:self.remember_term(t)
        elif "rel" in f:
            for t in f["args"]:self.remember_term(t)
            name=f["rel"];a=len(f["args"])
            require(name not in self.rarity or self.rarity[name]==a,f"inconsistent relation arity {name}")
            self.rarity[name]=a;self.relations[canon(f)]=f
        elif "not" in f:self.collect(f["not"])
        elif "bool" not in f:
            for g in next(iter(f.values())):self.collect(g)

    def var(self, kind, **fields):
        key=canon([kind,fields])
        if key in self.variables:return self.variables[key]["id"]
        if key in self.prevvars:id=self.prevvars[key]["id"]
        else:id=self.nextvar;self.nextvar+=1
        row={"id":id,"kind":kind,"key":key,**fields}
        require(key not in self.prevvars or row==self.prevvars[key],f"changed variable metadata {key}")
        self.variables[key]=row
        return id

    def eq(self,a,b):
        pair=sorted([a,b],key=canon)
        return self.var("equality",terms=pair)

    def rel(self,f):return self.var("relation",formula=f)

    def clause(self,lits,kind,**meta):
        # Keep tautologies explicit: provenance and clause IDs are literal.
        # Repeated identical literals are harmlessly contracted.
        lits=list(dict.fromkeys(lits))
        prov={"kind":kind,**meta};key=canon(prov)
        require(key not in self.clauses,f"duplicate clause provenance key {key}")
        if key in self.prevclauses:id=self.prevclauses[key]["id"]
        else:id=self.nextclause;self.nextclause+=1
        row={"id":id,"lits":lits,"provenance":prov,"key":key}
        require(key not in self.prevclauses or row==self.prevclauses[key],f"changed prior clause {key}")
        self.clauses[key]=row

    def gate(self,f):
        if "eq" in f:return self.eq(*f["eq"])
        if "rel" in f:return self.rel(f)
        key=canon(["gate",{"formula":f}])
        if key in self.variables:return self.variables[key]["id"]
        op=next(iter(f))
        args=[] if op=="bool" else ([f[op]] if op=="not" else f[op])
        xs=[self.gate(g) for g in args]
        y=self.var("gate",formula=f)
        if op=="bool": clauses=[[y if f["bool"] else -y]]
        elif op=="not": clauses=[[-y,-xs[0]],[y,xs[0]]]
        elif op=="and": clauses=[[-y,x] for x in xs]+[[y]+[-x for x in xs]]
        elif op=="or": clauses=[[y,-x] for x in xs]+[[-y]+xs]
        elif op=="implies":
            a,b=xs;clauses=[[y,a],[y,-b],[-y,-a,b]]
        elif op=="iff":
            a,b=xs;clauses=[[-y,-a,b],[-y,a,-b],[y,a,b],[y,-a,-b]]
        else:raise AssertionError(op)
        for j,cl in enumerate(clauses):self.clause(cl,"definition",formula=f,rule=op,index=j)
        return y

    def build(self):
        self.remember_term(C);self.remember_term(ZERO)
        for r in self.rs:self.collect(r["formula"])
        ts=[self.terms[k] for k in sorted(self.terms)]
        for a,b in itertools.combinations_with_replacement(ts,2):self.eq(a,b)
        for f in sorted(self.relations.values(),key=canon):self.rel(f)
        for a in ts:self.clause([self.eq(a,a)],"eq_reflexive",term=a)
        # Three orientations for each distinct triple; repeated triples follow
        # by reflexivity and tautology, unordered variable encodes symmetry.
        for a,b,c in itertools.combinations(ts,3):
            for x,y,z in ((a,b,c),(a,c,b),(b,a,c)):
                ante=[self.eq(x,y),self.eq(y,z)]
                self.clause([-p for p in ante]+[self.eq(x,z)],"eq_transitive",path=[x,y,z])
        groups={}
        for t in ts:
            if "fun" in t:groups.setdefault(t["fun"],[]).append(t)
        for name,terms in sorted(groups.items()):
            for a,b in itertools.combinations(terms,2):
                ante=[self.eq(x,y) for x,y in zip(a["args"],b["args"])]
                self.clause([-p for p in ante]+[self.eq(a,b)],"function_congruence",symbol=name,applications=[a,b])
        groups={}
        for f in sorted(self.relations.values(),key=canon):groups.setdefault(f["rel"],[]).append(f)
        for name,fs in sorted(groups.items()):
            for a,b in itertools.combinations(fs,2):
                ante=[self.eq(x,y) for x,y in zip(a["args"],b["args"])]
                for p,q in ((a,b),(b,a)):
                    self.clause([-v for v in ante]+[-self.rel(p),self.rel(q)],"relation_congruence",
                                symbol=name,from_atom=p,to_atom=q)
        for r in self.rs:
            y=self.gate(r["formula"])
            self.clause([y],"root",record_id=r["id"],record_kind=r["kind"],record_sha256=digest(r))
        require(set(self.prevvars)<=set(self.variables),"prior variables disappeared")
        require(set(self.prevclauses)<=set(self.clauses),"prior clauses disappeared")
        vs=sorted(self.variables.values(),key=lambda r:r["id"])
        cs=sorted(self.clauses.values(),key=lambda r:r["id"])
        require([v["id"] for v in vs]==list(range(1,len(vs)+1)),"variable id gap")
        require([c["id"] for c in cs]==list(range(1,len(cs)+1)),"clause id gap")
        return vs,cs,ts

def encode(m,reg,previous=None,allow_conditional=False,bases=None):
    rs=validate_manifest(m,bases)
    status=validate_registry(rs,reg,allow_conditional)
    vs,cs,ts=Encoder(rs,previous).build()
    return {"schema":OUTPUT,"authentication":status,"authentication_caveat":"external record-hash attestation, not a machine PV theorem checker",
            "manifest_sha256":digest(m),"review_registry_sha256":digest(reg),
            "records":[{"id":r["id"],"sha256":digest(r)} for r in rs],
            "terms":ts,"variables":vs,"clauses":cs}

def dimacs(s):
    return f"p cnf {len(s['variables'])} {len(s['clauses'])}\n"+"".join(" ".join(map(str,c["lits"]+ [0]))+"\n" for c in s["clauses"])

def load_bases(paths):
    schemas={}
    for path in paths:
        b=read(path)
        require(b.get("schema")=="pv-ground-provenance-v1","bad external schema basis")
        for id,entry in b["schemas"].items():
            require(id not in schemas or schemas[id]==entry,f"incompatible duplicate source schema {id}")
            schemas[id]=entry
    return schemas

def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="cmd",required=True)
    a=sub.add_parser("digests");a.add_argument("manifest");a.add_argument("--basis",action="append",default=[])
    a=sub.add_parser("encode");a.add_argument("manifest");a.add_argument("--registry",required=True)
    a.add_argument("--out",required=True);a.add_argument("--allow-conditional",action="store_true");a.add_argument("--previous");a.add_argument("--basis",action="append",default=[])
    args=p.parse_args();m=read(args.manifest);bases=load_bases(args.basis)
    if args.cmd=="digests":
        print(json.dumps([{"id":r["id"],"record_sha256":digest(r),"status":r["provenance"]["status"]} for r in validate_manifest(m,bases)],indent=2))
        return
    s=encode(m,read(args.registry),read(args.previous) if args.previous else None,args.allow_conditional,bases)
    out=Path(args.out);out.mkdir(parents=True,exist_ok=True)
    write(out/"stage.json",s);(out/"stage.cnf").write_text(dimacs(s))
    print(f"{s['authentication']}: {len(s['terms'])} terms, {len(s['variables'])} vars, {len(s['clauses'])} clauses")

if __name__=="__main__":main()
