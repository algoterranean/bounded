"""Independently transcribed *base* schemas of Jeřábek 2006 Definition 2.1.
Not a proof enumerator or compiler for Wrun. Used only with explicit matching
symbol spellings and normalized source-ground substitutions.
"""
import json
from pathlib import Path
def var(x): return {"var":x}
def con(x): return {"const":x}
def op(f,*a): return {"fun":f,"args":list(a)}
def le(a,b): return {"rel":"le","args":[a,b]}
def eq(a,b): return {"eq":[a,b]}
def neg(a): return {"not":a}
def conj(*a): return {"and":list(a)}
def disj(*a): return {"or":list(a)}
def imp(a,b): return {"implies":[a,b]}
def iff(a,b): return {"iff":[a,b]}
x,y=var("x"),var("y")
z=con("0");one=op("S",z);two=op("S",one)
S=lambda a:op("S",a)
add=lambda a,b:op("add",a,b)
mul=lambda a,b:op("mul",a,b)
msp=lambda a,b:op("msp",a,b)
half=lambda a:msp(a,one)
length=lambda a:op("len",a)
smash=lambda a,b:op("smash",a,b)
lt=lambda a,b:conj(le(a,b),neg(eq(a,b)))
base=[
 ("J06.basic.add0",["x"],eq(add(x,z),x)),
 ("J06.basic.addS",["x","y"],eq(add(x,S(y)),S(add(x,y)))),
 ("J06.basic.mul0",["x"],eq(mul(x,z),z)),
 ("J06.basic.mulS",["x","y"],eq(mul(x,S(y)),add(mul(x,y),x))),
 ("J06.basic.le0",["x"],le(z,x)),
 ("J06.basic.leS",["x","y"],iff(le(S(y),x),lt(y,x))),
 ("J06.basic.msp0",["x"],eq(msp(x,z),x)),
 ("J06.basic.mspS",["x","y"],disj(eq(msp(x,y),mul(two,msp(x,S(y)))),eq(msp(x,y),S(mul(two,msp(x,S(y))))))),
 ("J06.basic.len0",[],eq(length(z),z)),
 ("J06.basic.len_nonzero",["x"],imp(neg(eq(x,z)),eq(length(x),S(length(half(x)))))),
 ("J06.basic.smash01",[],eq(smash(z,one),one)),
 ("J06.basic.smash_rec",["x","y"],imp(neg(eq(x,z)),conj(eq(smash(x,one),mul(two,smash(half(x),one))),eq(smash(y,x),mul(smash(y,one),smash(y,half(x))))))),
]
def basis():
    return {"schema":"pv-ground-provenance-v1","fresh":"c",
    "signature":{"const":["0"],"fun":{"S":1,"add":2,"mul":2,"msp":2,"len":1,"smash":2},"rel":{"le":2}},
    "schemas":{i:{"kind":"pv_instance","vars":vs,"formula":f,"source":"Jeřábek, The strength of sharply bounded induction (2006), Def.2.1, https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2"} for i,vs,f in base}}
if __name__=="__main__":
    print(json.dumps(basis(),indent=2,sort_keys=True))
