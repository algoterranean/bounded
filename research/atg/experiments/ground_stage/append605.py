#!/usr/bin/env python3
"""Actual formed Qprefix604/FirstAppendHi604/Lo604 range theorem.
No claim that Qprefix604 computes the intended header scan yet, nor old-name alias.
Uses proved Bit598 range and exact checked composition definitions.
"""
import json,hashlib
from pathlib import Path
from encoder597 import Encoder,digest,write
import formation604 as form
import header604
import bit605
HERE=Path(__file__).resolve().parent
X={"const":"c"};ZERO=form.ZERO;ONE=form.ONE
F=form.fn;EQ=form.eq
HI=F("FirstAppendHi604",X);LO=F("FirstAppendLo604",X)
idx=header604.offset(X);idx1=F("S",idx)
def rng(t):return {"or":[EQ(t,ZERO),EQ(t,ONE)]}
GOAL={"and":[rng(HI),rng(LO)]}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def proof_input():
    lib=json.loads((HERE/"combined_formation604_605.json").read_text())
    fb=form.formation(lib)
    tb=json.loads((HERE/"bit605_theorem_basis.json").read_text())
    assert tb["formation_codes"]["Bit598"]==fb["formation_codes"]["Bit598"]
    records=[]
    for nm,j in [("hi",idx),("lo",idx1)]:
        sid="E605.Bit598.range";sc=tb["schemas"][sid];sub={"x":X,"i":j}
        assert sc["proof_certificate_sha256"]==sha(HERE/"bit605_certificate.json")
        records.append({"id":"E605.range."+nm,"kind":"pv_instance","formula":form.subst(sc["formula"],sub),
          "provenance":{"source":sc["source"],"citation":sc["citation"],"schema_id":sid,"substitution":sub,
                        "schema_sha256":digest(sc),"proof_certificate_sha256":sc["proof_certificate_sha256"]}})
    for nm in ("FirstAppendHi604","FirstAppendLo604"):
        sid="J06.formation."+nm+".def";sc=fb["schemas"][sid];sub={"x":X}
        records.append({"id":"E605.compose."+nm,"kind":"pv_instance","formula":form.subst(sc["formula"],sub),
          "provenance":{"source":sc["source"],"citation":sc["citation"],"schema_id":sid,"substitution":sub,
                        "schema_sha256":digest(sc),"formation_code":sc["formation_code"]}})
    records.append({"id":"E605.append.neggoal","kind":"proof_assumption","formula":{"not":GOAL},
                    "provenance":{"source":"discharged proof assumption, not an axiom"}})
    vs,cs,ts=Encoder(records).build()
    return records,vs,cs,ts,fb,tb
def gate(vs,f):
    return next(v["id"] for v in vs if v["kind"]=="gate" and v["formula"]==f)
def make():
    rec,vs,cs,ts,fb,tb=proof_input()
    clauses=[c["lits"] for c in cs]
    steps=[]
    for C in ([gate(vs,rng(HI))],[gate(vs,rng(LO))],[]):
        trace,bad=bit605.propagate(clauses,[-x for x in C])
        assert bad is not None,(C,len(trace))
        bit605.verify_rup(clauses,C,trace,bad)
        steps.append({"clause":C,"propagation":trace,"conflict_clause_id":bad});clauses.append(C)
    obj={"schema":"E605-append-rup-v1","records":rec,"goal":GOAL,"fresh_generalization_constants":["c"],
         "formation_basis_sha256":digest(fb),"bit_theorem_basis_sha256":digest(tb),
         "input_clause_sha256":digest(cs),"input_variable_sha256":digest(vs),
         "terms":len(ts),"variables":len(vs),"clauses":len(cs),"steps":steps}
    write(HERE/"append605_certificate.json",obj)
    print("formed append range proof",len(ts),len(vs),len(cs),len(steps),"RUP additions",sum(len(s["propagation"]) for s in steps),"reasons")
def verify():
    obj=json.loads((HERE/"append605_certificate.json").read_text())
    r,vs,cs,ts,fb,tb=proof_input()
    assert obj["records"]==r and obj["goal"]==GOAL and obj["formation_basis_sha256"]==digest(fb)
    assert obj["bit_theorem_basis_sha256"]==digest(tb)
    assert obj["input_clause_sha256"]==digest(cs) and obj["input_variable_sha256"]==digest(vs)
    clauses=[c["lits"] for c in cs]
    for s in obj["steps"]:
        bit605.verify_rup(clauses,s["clause"],s["propagation"],s["conflict_clause_id"]);clauses.append(s["clause"])
    assert clauses[-1]==[]
    print("formed append range proof literal replay passed")
def export():
    _,_,_,_,fb,tb=proof_input()
    basis=fb
    for sid,sc in tb["schemas"].items():
        if sid.startswith("E605.Bit598."):basis["schemas"][sid]=sc
    for nm,t in (("hi",HI),("lo",LO)):
        f={"or":[EQ(F(t["fun"],{"var":"x"}),ZERO),EQ(F(t["fun"],{"var":"x"}),ONE)]}
        basis["schemas"]["E605.FirstAppend604."+nm+".range"]={
            "kind":"pv_instance","vars":["x"],"formula":f,
            "source":"E605 actual formed append composition + previously certified Bit range, finite RUP proof",
            "citation":"experiments/ground_stage/append605_certificate.json; bit605_certificate.json; Jeřábek Def2.2",
            "proof_certificate_sha256":sha(HERE/"append605_certificate.json"),
            "formation_code":fb["formation_codes"][t["fun"]]}
    records=[]
    for nm,j in [("hi",idx),("lo",idx1)]:
        for typ in ("range","decomp"):
            sid="E605.Bit598."+typ;sc=basis["schemas"][sid];sub={"x":X,"i":j}
            records.append({"id":"E605.formed.bit."+nm+"."+typ,"kind":"pv_instance","formula":form.subst(sc["formula"],sub),
              "provenance":{"source":sc["source"],"citation":sc["citation"],"status":"reviewed","schema_id":sid,"substitution":sub,
                            "schema_sha256":digest(sc),"proof_certificate_sha256":sc["proof_certificate_sha256"],
                            "scope":"actual formed Qprefix604 term; no prefix algorithm/header agreement or old Qprefix598 identity"}})
        sid="E605.FirstAppend604."+nm+".range";sc=basis["schemas"][sid];sub={"x":X}
        records.append({"id":"E605.formed.append."+nm+".range","kind":"pv_instance","formula":form.subst(sc["formula"],sub),
          "provenance":{"source":sc["source"],"citation":sc["citation"],"status":"reviewed","schema_id":sid,"substitution":sub,
                        "schema_sha256":digest(sc),"proof_certificate_sha256":sc["proof_certificate_sha256"],
                        "scope":"actual formed bit value range only; no exact native header offset agreement yet"}})
    write(HERE/"append605_theorem_basis.json",basis)
    write(HERE/"append605_ground_review_proposed.json",{"schema":"pv-ground-stage-v1","records":records})
    print("exported",len(records),"actual formed offset/range/decomp theorem instances (proposed review)")
if __name__=="__main__":
    make();verify();export()
