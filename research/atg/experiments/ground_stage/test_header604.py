"""Ordinary finite evaluation of the actual declared guarded recurrences.
Not a proof checker for the intended algorithm's universal PV correctness.
"""
from functools import cache
import random
from header604 import library,requests,nat,offset
from formation604 import *
D={d["name"]:d for d in library()["symbols"]}
guards=[0,0] # checked/pass, overflow
def ev(t,env):
    if "var" in t:return env[t["var"]]
    if "const" in t:return 0 if t["const"]=="0" else call(t["const"],())
    return call(t["fun"],tuple(ev(a,env) for a in t["args"]))
@cache
def call(n,args):
    if n=="S":return args[0]+1
    if n=="add":return sum(args)
    if n=="mul":return args[0]*args[1]
    if n=="msp":return args[0]>>args[1]
    if n=="len":return args[0].bit_length()
    if n=="smash":return 1<<(args[0].bit_length()*args[1].bit_length())
    d=D[n]
    if d["kind"]=="term":return ev(d["body"],dict(zip(d["params"],args)))
    xs=args[:-1];y=args[-1]
    if y==0:h=call(d["g"],xs)
    else:
        j=y>>1;z=call(n,xs+(j,))
        h=call(d["h1" if y&1 else "h0"],xs+(j,z))
    b=call(d["bound"],args)
    guards[0]+=1
    if h>b:
        guards[1]+=1
        return 0 # permissible standard completion when guard fails
    return h
def ref_prefix(c,k):
    n=max(0,c.bit_length()-1)
    j=0
    while j<min(k,n) and (c>>j)&1:j+=1
    return j
def one(c):
    n=c.bit_length()
    q=ref_prefix(c,n)
    assert call("Qprefix604",(c,))==q
    for z in (0,1,c,c>>1):
        assert call("PrefixScan604",(z,c))==ref_prefix(c,z.bit_length())
    a=q+1+(q+1).bit_length()+10
    hi=(c>>a)&1;lo=(c>>(a+1))&1
    assert call("FirstAppendHi604",(c,))==hi
    assert call("FirstAppendLo604",(c,))==lo
    assert call("T604",(c,))==(5543854079 if hi else 7689240575)
def main():
    rng=random.Random(604); data=list(range(4096))+[rng.getrandbits(rng.randrange(1,90)) for _ in range(200)]
    for c in data:one(c)
    assert guards[1]==0
    print("L604 header ordinary recurrence controls",len(data),"codes",guards[0],"checked recursive guard instances, zero overflow; marker, bit offsets, candidate matched R598 intended arithmetic")
if __name__=="__main__":main()
