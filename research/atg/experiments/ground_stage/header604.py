"""Formation-only extension toward actual R598 prefix/append/candidate helper.
Genuine Def2.2 declarations; intended algorithm semantics NEED guard proofs.
No W_short/Run symbol, no unguarded step axiom here.
"""
import json
from pathlib import Path
from formation604 import *
def nat(n):
    if n==0:return ZERO
    if n==1:return ONE
    w=fn("mul",TWO,nat(n//2))
    return fn("S",w) if n%2 else w
x,y,z=map(var,("x","y","z"))
def offset(t):
    q=fn("Qprefix604",t)
    return fn("add",fn("add",fn("add",q,ONE),fn("len",fn("add",q,ONE))),nat(10))
def library():
    L=helper_library()
    def term(n,p,b):L["symbols"].append({"name":n,"kind":"term","params":p,"body":b})
    def rec(n,p,g,h0,h1,b):L["symbols"].append({"name":n,"kind":"rec","params":p,"g":g,"h0":h0,"h1":h1,"bound":b})
    # NZ: use same G/H1/B. Its intended truth-function needs genuine guards.
    rec("NZRec604",["x"],"G604","H1604","H1604","B604")
    term("NZ604",["x"],fn("NZRec604",ZERO,x))
    # Flag: all |z| scanned bits are ones and below raw marker.
    j=fn("len",y)
    term("GOne604",["x"],ONE)
    term("HFlag604",["x","y","z"],fn("mul",fn("mul",z,fn("Bit598",x,j)),fn("NZ604",fn("msp",x,fn("S",j)))))
    rec("Flag604",["x"],"GOne604","HFlag604","HFlag604","B604")
    term("HCountEven604",["x","y","z"],fn("add",z,fn("Flag604",x,fn("mul",TWO,y))))
    term("HCountOdd604",["x","y","z"],fn("add",z,fn("Flag604",x,fn("S",fn("mul",TWO,y)))))
    term("LenBound604",["x","y"],fn("len",y))
    rec("Count604",["x"],"G604","HCountEven604","HCountOdd604","LenBound604")
    term("PrefixScan604",["z","x"],fn("Count604",x,z))
    term("Qprefix604",["x"],fn("PrefixScan604",x,x))
    term("FirstAppendHi604",["x"],fn("Bit598",x,offset(x)))
    term("FirstAppendLo604",["x"],fn("Bit598",x,fn("S",offset(x))))
    # Choice a if nonzero tested selector, b otherwise; bound a+b.
    a,b=map(var,("a","b"))
    term("GChoice604",["a","b"],b)
    term("HChoice604",["a","b","y","z"],a)
    term("BChoice604",["a","b","y"],fn("add",a,b))
    rec("Choose604",["a","b"],"GChoice604","HChoice604","HChoice604","BChoice604")
    term("T604",["x"],fn("Choose604",nat(5543854079),nat(7689240575),fn("FirstAppendHi604",x)))
    return L
def requests():
    C=const("c");rq=bit_requests(C,offset(C),"L604.hibit")+bit_requests(C,fn("S",offset(C)),"L604.lobit")
    for n in ["PrefixScan604","Qprefix604","FirstAppendHi604","FirstAppendLo604","T604"]:
        s={"z":C,"x":C} if n=="PrefixScan604" else {"x":C}
        rq.append({"id":"L604.header."+n,"schema_id":"J06.formation."+n+".def","substitution":s})
    return rq
if __name__=="__main__":
    L=library();Q=requests();B,M=ground(L,Q)
    for n,d in [("header604_library.json",L),("header604_requests.json",Q),("header604_basis.json",B),("header604_ground.json",M)]:
      Path(n).write_text(json.dumps(d,indent=2,sort_keys=True)+"\n")
    print("Header formation",len(L["symbols"]),"declarations",len(B["schemas"]),"literal source matrices",len(M["records"]),"actual guarded/term records; algorithm agreement pending proof")
