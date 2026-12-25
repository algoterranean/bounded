"""L596: literal ground substitutions of Jeřábek's PV₁ presentation.
Human source review, executable schema substitution; NOT a complete PV proof checker.
"""
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
CIT="https://users.math.cas.cz/~jerabek/papers/t02.pdf"
def v(x): return {"var":x}
def c(x): return {"const":x}
def f(x,*a): return {"fun":x,"args":list(a)}
def eq(x,y):return {"eq":[x,y]}
def le(x,y):return {"rel":"le","args":[x,y]}
def neg(x):return {"not":x}
def AND(*x):return {"and":list(x)}
def OR(*x):return {"or":list(x)}
def imp(x,y):return {"implies":[x,y]}
def iff(x,y):return {"iff":[x,y]}
def lt(x,y):return AND(le(x,y),neg(eq(x,y)))
ZERO=c("0"); ONE=f("S",ZERO); TWO=f("S",ONE); C=c("c")
X=v("x");Y=v("y");Z=v("z")
S=lambda x:f("S",x); add=lambda x,y:f("add",x,y); mul=lambda x,y:f("mul",x,y)
msp=lambda x,y:f("msp",x,y); len_=lambda x:f("len",x); smash=lambda x,y:f("smash",x,y)
BASIC=[
 ("J06.basic.add0",["x"],eq(add(X,ZERO),X),{"x":C}),
 ("J06.basic.addS",["x","y"],eq(add(X,S(Y)),S(add(X,Y))),{"x":C,"y":ZERO}),
 ("J06.basic.mul0",["x"],eq(mul(X,ZERO),ZERO),{"x":C}),
 ("J06.basic.mulS",["x","y"],eq(mul(X,S(Y)),add(mul(X,Y),X)),{"x":C,"y":ZERO}),
 ("J06.basic.le0",["x"],le(ZERO,X),{"x":C}),
 ("J06.basic.leS",["x","y"],iff(le(S(Y),X),lt(Y,X)),{"x":C,"y":ZERO}),
 ("J06.basic.msp0",["x"],eq(msp(X,ZERO),X),{"x":C}),
 ("J06.basic.mspS",["x","y"],OR(eq(msp(X,Y),mul(TWO,msp(X,S(Y)))),eq(msp(X,Y),S(mul(TWO,msp(X,S(Y)))))),{"x":C,"y":ZERO}),
 ("J06.basic.len0",[],eq(len_(ZERO),ZERO),{}),
 ("J06.basic.len_nonzero",["x"],imp(neg(eq(X,ZERO)),eq(len_(X),S(len_(msp(X,ONE))))),{"x":C}),
 ("J06.basic.smash01",[],eq(smash(ZERO,ONE),ONE),{}),
 ("J06.basic.smash_rec",["x","y"],imp(neg(eq(X,ZERO)),AND(eq(smash(X,ONE),mul(TWO,smash(msp(X,ONE),ONE))),eq(smash(Y,X),mul(smash(Y,ONE),smash(Y,msp(X,ONE)))))),{"x":C,"y":C}),
]
SOURCE="Emil Jeřábek, The strength of sharply bounded induction (2006), Definition 2.1, p. 2; these are the open matrices of the displayed universally closed basic axioms of T^0_2, included in his PV_1 by Definition 2.2, p. 3."
SIGN={"const":["0","c"],"fun":{"S":1,"add":2,"mul":2,"msp":2,"len":1,"smash":2},"rel":{"le":2}}
def subst(t,s):
    if isinstance(t,list): return [subst(x,s) for x in t]
    if not isinstance(t,dict): return t
    if set(t)=={"var"}:return s[t["var"]]
    return {k:subst(v,s) for k,v in t.items()}
def basis_and_records():
    schemas={}
    records=[]
    for i,vs,p,s in BASIC:
        schemas[i]={"kind":"pv_instance","vars":vs,"formula":p,"source":SOURCE,"citation":CIT+"#page=2"}
        records.append({"id":i+".ground-c","kind":"pv_instance","formula":subst(p,s),"provenance":{"source":SOURCE,"citation":CIT+"#page=2","status":"reviewed","schema_id":i,"substitution":s}})
    # Two actual source instances also authenticate 0 != S(0) from the relation
    # axioms and equality congruence, without an asserted unproved arithmetic fact.
    for i,s in [("J06.basic.le0",{"x":ZERO}),("J06.basic.leS",{"x":ZERO,"y":ZERO})]:
        records.append({"id":i+".ground-0","kind":"pv_instance","formula":subst(schemas[i]["formula"],s),"provenance":{"source":SOURCE,"citation":CIT+"#page=2","status":"reviewed","schema_id":i,"substitution":s}})
    return {"schema":"pv-ground-provenance-v1","signature":SIGN,"schemas":schemas}, {"schema":"pv-ground-stage-v1","records":records}
def main():
    basis,manifest=basis_and_records()
    for name,data in [("arithmetic596_basis.json",basis),("arithmetic596.json",manifest)]:
        (HERE/name).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    for r in manifest["records"]:
        p=r["provenance"]; sc=basis["schemas"][p["schema_id"]]
        assert set(sc["vars"])==set(p["substitution"])
        assert subst(sc["formula"],p["substitution"])==r["formula"]
    print("L596 literal base instances",len(manifest["records"]),"source schemas",len(basis["schemas"]),"all substitutions reconstructed")
if __name__=="__main__":main()
