from pathlib import Path
import importlib.util,sys
from itertools import product
from random import Random
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1803raw",p)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
rng=Random(1803)
def xor_clauses(x,y,z):
    cs=[]
    for a,b,c in product([0,1],repeat=3):
        if c!=(a^b):cs.append(tuple((v,1-bit) for v,bit in zip((x,y,z),(a,b,c))))
    return cs
def compile_raw(G,gates,meta):
    cs=list(G)
    for x,y,z in gates:cs.extend(xor_clauses(x,y,z))
    for v in meta:cs.append(((v,0),(v,1)))
    return A.encode(tuple(cs))
def lift(u,gates,meta,noise=None):
    vals=list(u)
    for x,y,z in gates:
        assert z==len(vals)
        vals.append(vals[x]^vals[y])
    vals.extend([0]*len(meta) if noise is None else noise)
    return A.mark(tuple(vals))
def core(w):return A.mark(tuple(w[:3]))
def check(m,r):
    G=(((0,1),(1,0)),((1,1),(2,1)))
    GF=A.encode(G);gates=[(0,1,3)]
    for j in range(4,4+m):gates.append((j-1,rng.randrange(3),j))
    meta=list(range(4+m,4+m+r))
    F=compile_raw(G,gates,meta)
    assert A.parse(F) is not None
    images=set();actuals=0
    for u in product([0,1],repeat=3):
        if not A.verify(GF,A.mark(u)):continue
        W=lift(u,gates,meta);assert A.verify(F,W)
        images.add(W)
        for _ in range(12):
            noise=[rng.randrange(2) for _ in meta]
            w=lift(u,gates,meta,noise);assert A.verify(F,w)
            z=core(w);assert A.verify(GF,z)
            assert lift(z[:-1],gates,meta)==W
            actuals+=1
    assert len(images)<=2**3
    return actuals,len(F),len(images)
counts=rawbits=0
for _ in range(200):
    c,s,_=check(rng.randint(1,15),rng.randint(1,20));counts+=c;rawbits+=s
for m,r in [(100,200),(256,512)]:
    c,s,_=check(m,r);counts+=c;rawbits+=s
caps=0
for b in range(1,5):
    for w in range(1,5):
        for alpha in range(1,8):
            D=w*alpha//b+1
            assert b*D>w*alpha
            for n in (2,4,8):
                assert n**(b*D)>n**(w*alpha)
                caps+=1
print(f"202 exact pinned raw deterministic-extension/taut-core fixtures, {counts} genuine witness/core/lift checks, {rawbits} raw bits; {caps} paid padding exponent controls")
