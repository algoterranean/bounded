"""Formation negative controls + literal exact substitution checks."""
import copy,json
from pathlib import Path
from formation604 import *
from provenance601 import check
def reject(label,lib,request=None):
    try:
        if request is None:formation(lib)
        else:ground(lib,request)
    except (ValueError,TypeError,KeyError) as e:
        print("REJECT",label,":",e)
    else:raise AssertionError("accepted "+label)
def main():
    lib=helper_library()
    req=bit_requests(const("c"),ZERO)+bit_requests(const("c"),ONE,prefix="L604.bit1")
    B,M=ground(lib,req)
    apart=Path(__file__).parent
    assert B==json.loads((apart/"formation604_basis.json").read_text())
    assert M==json.loads((apart/"formation604_ground.json").read_text())
    assert check(M,B)["records"]==28
    R=B["schemas"];rg="J06.formation.LSBRec604."
    assert set(R[rg+"bound"]["formula"])=={"rel","args"}
    for suffix in ("base","even","odd"):assert set(R[rg+suffix]["formula"])=={"implies"}
    assert R[rg+"even"]["formula"]["implies"][0]["and"][0]==neg(eq(var("y"),ZERO))
    def alter(label,func):
        bad=copy.deepcopy(lib);func(bad["symbols"]);reject(label,bad)
    alter("fresh c in source definition",lambda s:s[0].update(body=const("c")))
    alter("undeclared opaque function",lambda s:s[0].update(body=fn("opaque",var("x"))))
    alter("forward dependency",lambda s:s[0].update(body=fn("Bit598",var("x"),ZERO)))
    alter("self recursion in term",lambda s:s[0].update(body=fn("G604",var("x"))))
    alter("unbound free variable",lambda s:s[0].update(body=var("y")))
    alter("wrong primitive arity",lambda s:s[0].update(body={"fun":"S","args":[]}))
    alter("logical formula supplied as term",lambda s:s[0].update(body=eq(ZERO,ZERO)))
    alter("duplicate structural alias",lambda s:s.insert(1,{"name":"Alias","kind":"term","params":["z"],"body":ZERO}))
    alter("wrong rec constituent arity",lambda s:s[4].update(h1="G604"))
    alter("missing value bound",lambda s:s[4].pop("bound"))
    alter("user supplied unguarded step",lambda s:s[4].update(step=ONE))
    alter("duplicate name",lambda s:s[1].update(name="G604"))
    badreq=copy.deepcopy(req);badreq[0]["substitution"]["x"]=var("x");reject("ungrounded substitution",lib,badreq)
    print("L604 controls 6 valid declarations,9 exact schema matrices,28 grounded instances via Z601 syntax/substitution checker;13 invalid cases rejected")
if __name__=="__main__":main()
