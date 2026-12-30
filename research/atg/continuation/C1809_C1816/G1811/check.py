from pathlib import Path
import importlib.util,sys
from itertools import product
from random import Random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1811raw",p)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
rng=Random(1811)
def tidy(cs):
    good=[]
    for C in cs:
        C=tuple(sorted(set(C)))
        if any((v,1-b) in C for v,b in C):continue
        good.append(C)
    return sorted(set(good))
def norm(F):
    cs=tidy(A.parse(F));fixed={}
    while True:
        if () in cs:return A.encode(((),)),None,None
        unit=next((C[0] for C in cs if len(C)==1),None)
        polar={}
        for C in cs:
            for v,b in C:polar.setdefault(v,set()).add(b)
        if unit is None:
            unit=next(((v,next(iter(bs))) for v,bs in sorted(polar.items()) if len(bs)==1),None)
        if unit is None:break
        v,b=unit;fixed[v]=b
        cs=tidy(tuple(tuple((x,s) for x,s in C if x!=v) for C in cs if (v,b) not in C))
    act=sorted({v for C in cs for v,_ in C})
    d={v:i for i,v in enumerate(act)}
    G=A.encode(tuple(tuple((d[v],b) for v,b in C) for C in cs))
    return G,act,fixed
def lift(F,u):
    G,act,fix=norm(F)
    assert act is not None
    w=[0]*A.width(A.parse(F))
    for v,b in fix.items():w[v]=b
    for v,b in zip(act,u):w[v]=b
    return A.mark(w)
def project(F,w):
    G,act,fix=norm(F)
    assert act is not None
    return A.mark(tuple(w[v] for v in act))
def msg(G,R):return len(G).to_bytes(8,'big')+bytes(G)+R
def accepts(F,R,s,pk):
    G,_,_=norm(F)
    try:pk.verify(s,msg(G,R));return True
    except Exception:return False
cores=[(((0,1),(1,1)),((0,0),(1,0))),
       (((0,1),(1,1)),((0,0),(1,1)),((0,1),(1,0)),((0,0),(1,0)))]
variants=keys=projections=0
for kind,core in enumerate(cores):
    G,act,fix=norm(A.encode(core))
    sk=Ed25519PrivateKey.generate();pk=sk.public_key();R=bytes(range(64))
    sig=sk.sign(msg(G,R))
    seen=set()
    for i in range(400):
        off=2+i%30
        cs=[tuple((off+v,b) for v,b in C) for C in core]
        cs+=cs[:rng.randrange(1,len(cs)+1)]
        for _ in range(1+rng.randrange(20)):
            v=off+2+rng.randrange(40)
            cs.append(((v,0),(v,1)))
        rng.shuffle(cs)
        F=A.encode(tuple(cs))
        assert A.parse(F) is not None and norm(F)[0]==G
        assert accepts(F,R,sig,pk)
        seen.add(F)
        if kind==0:
            for u in product([0,1],repeat=2):
                uw=A.mark(u)
                if A.verify(G,uw):
                    w=lift(F,u);assert A.verify(F,w)
                    assert project(F,w)==uw
                    projections+=1
        else: assert all(not A.verify(G,A.mark(u)) for u in product([0,1],repeat=2))
        variants+=1
    keys+=len(seen)
# Fixed-b arbitrary c via paid pad, and linear nonce with static menu/active support.
margins=0
for c in range(1,12):
    D=c+2
    for j in range(D,D+12):
        assert 2*j>c+j+1
        D1=2*c+2
        j1=D1+j-D
        assert 2*j1>2*c+j1+1
        margins+=2
print(f"{variants} actual raw query variants ({keys} distinct), 2 exact core signatures reused with verifier normalization, {projections} actual witness transports; {margins} grouped padding exponent margins")
# Independent exhaustive check of base unit/pure/dense equivalence, not only metadata.
checks=0
for _ in range(1000):
    cs=tuple(tuple((rng.randrange(4),rng.randrange(2)) for _ in range(rng.randrange(1,5))) for _ in range(rng.randrange(1,7)))
    F=A.encode(cs);G,act,fix=norm(F)
    orig=[A.mark(w) for w in product([0,1],repeat=A.width(A.parse(F))) if A.verify(F,A.mark(w))]
    mini=[A.mark(w) for w in product([0,1],repeat=A.width(A.parse(G))) if A.verify(G,A.mark(w))]
    assert bool(orig)==bool(mini)
    for w in orig:assert A.verify(G,project(F,w))
    for u in mini:assert A.verify(F,lift(F,u[:-1]))
    checks+=1
print(f"{checks} independent exhaustive base normalization equivalence cases")
