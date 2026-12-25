#!/usr/bin/env python3
"""Actual local BIT proof from Jeřábek Def2.1/2.2 source instances.
No evaluation of x/i, no opaque SAT solver. Proof-only fresh constants c,i605
are generalized; the negated goal is explicitly a proof assumption, never a
reviewed manifest root. Source review and formation checking remain external.
"""
import hashlib,json
from pathlib import Path
import formation604 as form
from encoder597 import Encoder,canon,digest,write

HERE=Path(__file__).resolve().parent
X={"const":"c"}; I={"const":"i605"}; ZERO=form.ZERO; ONE=form.ONE; TWO=form.TWO
F=form.fn; EQ=form.eq
Z=F("msp",X,I); U=F("msp",X,F("S",I)); E=F("mul",TWO,U); O=F("S",E)
BIT=F("Bit598",X,I)
RANGE={"or":[EQ(BIT,ZERO),EQ(BIT,ONE)]}
DECOMP=EQ(Z,F("add",E,BIT))
GOAL={"and":[RANGE,DECOMP]}
def record(id,kind,formula,provenance):return dict(id=id,kind=kind,formula=formula,provenance=provenance)

def proof_input():
    # Regenerate L604 genuine formation matrices from finite declaration syntax.
    fb=form.formation(form.helper_library())
    ab=json.loads((HERE/"arithmetic596_basis.json").read_text())
    records=[]
    base_requests=[
        ("le0.z","J06.basic.le0",{"x":ZERO}),
        ("le0.o","J06.basic.le0",{"x":ONE}),
        ("leS.z","J06.basic.leS",{"x":ZERO,"y":ZERO}),
        ("leS.o","J06.basic.leS",{"x":ONE,"y":ZERO}),
        ("mspS","J06.basic.mspS",{"x":X,"y":I}),
        ("mul0","J06.basic.mul0",{"x":TWO}),
        ("add0","J06.basic.add0",{"x":E}),
        ("addS","J06.basic.addS",{"x":E,"y":ZERO}),
    ]
    for id,sid,sub in base_requests:
        sc=ab["schemas"][sid]
        assert set(sub)==set(sc["vars"])
        records.append(record("E605."+id,"pv_instance",form.subst(sc["formula"],sub),
            {"source":sc["source"],"citation":sc["citation"],"proof_context":"two fresh generalization constants",
             "schema_id":sid,"substitution":sub,"schema_sha256":digest(sc)}))
    for req in form.bit_requests(X,I):
        sc=fb["schemas"][req["schema_id"]];sub=req["substitution"]
        assert set(sub)==set(sc["vars"])
        records.append(record(req["id"],"pv_instance",form.subst(sc["formula"],sub),
            {"source":sc["source"],"citation":sc["citation"],"proof_context":"two fresh generalization constants",
             "schema_id":req["schema_id"],"substitution":sub,"schema_sha256":digest(sc),
             "formation_code":sc["formation_code"]}))
    records.append(record("E605.negated.goal","proof_assumption",{"not":GOAL},
                          {"source":"proof by contradiction; discharged, never a PV axiom"}))
    vs,cs,ts=Encoder(records).build()
    # No untrusted reviewed registry is generated: this is a proof-only CNF
    # with source schemas and an explicitly discharged assumption.
    return records,vs,cs,ts,{"arithmetic_basis_sha256":digest(ab),"formation_basis_sha256":digest(fb)}

def eq_id(vs,a,b):
    k=canon(["equality",{"terms":sorted([a,b],key=canon)}])
    return next(v["id"] for v in vs if v["key"]==k)

def propagate(clauses,assumptions):
    """Unit propagation producer. Return reasons and falsified clause ID."""
    from collections import defaultdict,deque
    occ=defaultdict(list)
    for i,C in enumerate(clauses,1):
        for l in C:occ[l].append(i)
    assignment={};todo=deque();trace=[]
    def add(l,reason):
        prev=assignment.get(abs(l))
        if prev is not None:return prev==(l>0)
        assignment[abs(l)]=l>0;todo.append(l)
        if reason is not None:trace.append([l,reason])
        return True
    for a in assumptions:
        if not add(a,None):raise ValueError("contradictory RUP assumptions")
    def examine(i):
        C=clauses[i-1]; un=[]
        for l in C:
            v=assignment.get(abs(l))
            if v is None:un.append(l)
            elif v==(l>0):return None
        if not un:return i
        if len(un)==1 and not add(un[0],i):return i
        return None
    for i,C in enumerate(clauses,1):
        if len(C)<=1:
            bad=examine(i)
            if bad:return trace,bad
    while todo:
        x=todo.popleft()
        for i in occ[-x]:
            bad=examine(i)
            if bad:return trace,bad
    return trace,None

def verify_rup(clauses,learned,trace,bad):
    """Independent local reasons validation, not a rerun of propagation."""
    ass={}
    def set_lit(l):
        assert abs(l) not in ass or ass[abs(l)]==(l>0),"conflicting assignment"
        ass[abs(l)]=l>0
    for l in learned:set_lit(-l)
    def value(l):
        return None if abs(l) not in ass else ass[abs(l)]==(l>0)
    for l,i in trace:
        assert 1<=i<=len(clauses)
        C=clauses[i-1]
        assert l in C and value(l) is None
        assert all(value(k) is False for k in C if k!=l),(l,i,C)
        set_lit(l)
    assert 1<=bad<=len(clauses) and all(value(k) is False for k in clauses[bad-1]),(bad,clauses[bad-1])

def make():
    records,vs,cs,ts,basis=proof_input()
    clauses=[c["lits"] for c in cs]
    A=eq_id(vs,Z,E);B=eq_id(vs,Z,O);U0=eq_id(vs,U,ZERO);Z1=eq_id(vs,ZERO,ONE)
    learn=[[-Z1],[-A,-U0],[-A,U0],[-B],[-A],[]]
    steps=[]
    for C in learn:
        trace,bad=propagate(clauses,[-l for l in C])
        if bad is None:raise RuntimeError(("not RUP",C,len(trace)))
        verify_rup(clauses,C,trace,bad)
        steps.append({"clause":C,"propagation":trace,"conflict_clause_id":bad})
        clauses.append(C)
    obj={"schema":"E605-bit-rup-v1","basis_hashes":basis,"proof_records":records,
         "goal":GOAL,"fresh_generalization_constants":["c","i605"],
         "input_clause_sha256":digest(cs),"input_variable_sha256":digest(vs),
         "variables":len(vs),"clauses":len(cs),"terms":len(ts),"steps":steps}
    write(HERE/"bit605_certificate.json",obj)
    print("E605 BIT proof:",len(ts),"terms,",len(vs),"variables,",len(cs),"clauses;",
          len(steps),"RUP additions,",sum(len(s["propagation"]) for s in steps),"checked unit reasons")
    return obj

def verify(path):
    obj=json.loads(Path(path).read_text())
    records,vs,cs,ts,basis=proof_input()
    assert obj["schema"]=="E605-bit-rup-v1"
    assert obj["proof_records"]==records and obj["basis_hashes"]==basis and obj["goal"]==GOAL
    assert obj["fresh_generalization_constants"]==["c","i605"]
    assert obj["input_clause_sha256"]==digest(cs) and obj["input_variable_sha256"]==digest(vs)
    clauses=[c["lits"] for c in cs]
    for s in obj["steps"]:
        verify_rup(clauses,s["clause"],s["propagation"],s["conflict_clause_id"])
        clauses.append(s["clause"])
    assert clauses[-1]==[]
    print("E605 independently replayed all literal RUP reasons; source review remains separate")

if __name__=="__main__":
    import sys
    if len(sys.argv)>1 and sys.argv[1]=="verify":verify(HERE/"bit605_certificate.json")
    else:make();verify(HERE/"bit605_certificate.json")
