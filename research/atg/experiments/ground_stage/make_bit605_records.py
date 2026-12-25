"""Export proved universal bit helper formulas and selected literal instances.
Authentication status reviewed is proposed subject to independent source/RUP
review; no registry minted. Offset(c) with unformed Qprefix stays conditional.
"""
import json,hashlib
from pathlib import Path
from encoder597 import digest,write
import bit605 as proof
import formation604 as form
HERE=Path(__file__).resolve().parent
pv=json.loads((HERE/"bit605_certificate.json").read_text())
sha=hashlib.sha256((HERE/"bit605_certificate.json").read_bytes()).hexdigest()
proof.verify(HERE/"bit605_certificate.json")

def replace(t):
    if isinstance(t,list):return [replace(x) for x in t]
    if isinstance(t,dict):
        if t==proof.X:return {"var":"x"}
        if t==proof.I:return {"var":"i"}
        return {k:replace(v) for k,v in t.items()}
    return t
F=form.fn;ZERO=form.ZERO;ONE=form.ONE;TWO=form.TWO
X={"var":"x"};I={"var":"i"};Q={"var":"q"};C={"const":"c"}
def nat(n):
    if n==0:return ZERO
    if n==1:return ONE
    x=F("mul",TWO,nat(n//2));return F("S",x) if n%2 else x
def offset(q):return F("add",F("add",F("add",q,ONE),F("len",F("add",q,ONE))),nat(10))
lib=form.helper_library()
lib["symbols"] += [
    {"name":"AppendHi605","kind":"term","params":["x","q"],"body":F("Bit598",X,offset(Q))},
    {"name":"AppendLo605","kind":"term","params":["x","q"],"body":F("Bit598",X,F("S",offset(Q)))},
]
basis=form.formation(lib)
for nm,obj in [("range",proof.RANGE),("decomp",proof.DECOMP)]:
    basis["schemas"]["E605.Bit598."+nm]={
        "kind":"pv_instance","vars":["x","i"],"formula":replace(obj),
        "source":"E605 checked finite source-instance RUP proof, discharge negated conjunction, generalize fresh c and i605, project conjunction",
        "citation":"experiments/ground_stage/bit605_certificate.json; Jeřábek 2006 Def2.1/2.2 pp.2-3",
        "proof_certificate_sha256":sha,"formation_code":basis["formation_codes"]["Bit598"],
        "proof_goal_conjunct":nm
    }
def record(id,sid,sub,status="reviewed",detail=None):
    sc=basis["schemas"][sid]
    p={"source":sc["source"],"citation":sc["citation"],"status":status,
       "schema_id":sid,"substitution":sub,"schema_sha256":digest(sc)}
    if "proof_certificate_sha256" in sc:p["proof_certificate_sha256"]=sha
    if "formation_code" in sc:p["formation_code"]=sc["formation_code"]
    if detail:p["detail"]=detail
    return {"id":id,"kind":"pv_instance","formula":form.subst(sc["formula"],sub),"provenance":p}
rs=[]
for nm,j in (("0",ZERO),("1",ONE)):
    for typ in ("range","decomp"):
        rs.append(record("E605.bit."+nm+"."+typ,"E605.Bit598."+typ,{"x":C,"i":j}))
# Actual formed parameterized first-row bit helpers, on x=c,q=0 for materialized
# ground example only; no assertion Qprefix(c)=0.
for nm in ("Hi","Lo"):
    rs.append(record("E605.append."+nm+".demo","J06.formation.Append"+nm+"605.def",{"x":C,"q":ZERO}))
write(HERE/"bit605_theorem_basis.json",basis)
write(HERE/"bit605_formation_library.json",lib)
write(HERE/"bit605_ground_review_proposed.json",{"schema":"pv-ground-stage-v1","records":rs})
# These have a genuine proof of the general Bit theorem but the substituted
# Qprefix598 term and actual FirstAppend symbols are not yet formed.
q=F("Qprefix598",C)
conditional=[]
for nm,j in (("hi",offset(q)),("lo",F("S",offset(q)))):
    for typ in ("range","decomp"):
        conditional.append(record("E605.bit.offset."+nm+"."+typ,"E605.Bit598."+typ,
              {"x":C,"i":j},"conditional","Actual universal Bit theorem checked, but Qprefix598 term realization/identity not yet authenticated. No native claim."))
write(HERE/"bit605_offset_conditional.json",{"schema":"pv-ground-stage-v1","records":conditional})
print("E605 exported theorem basis and",len(rs),"proposed reviewed ground records;",len(conditional),"conditional offset records")
