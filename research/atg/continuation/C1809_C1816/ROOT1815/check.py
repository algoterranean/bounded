"""Actual raw separator row cover; exhaustive small local truth only for controls."""
import importlib.util,sys,itertools,random
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1815)
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=sk.public_key()
def restrict(C, s):
    out=[]
    for c in C:
        if any(v in s and s[v]==b for v,b in c):continue
        d=tuple(sorted(set((v,b) for v,b in c if v not in s)))
        if any((v,1-b) in d for v,b in d):continue
        if d not in out:out.append(d)
    return out
def components(C):
    if any(not c for c in C):return [(a.encode(((),)),())]
    remaining=list(C);out=[]
    while remaining:
        cs=[remaining.pop(0)];V={v for v,_ in cs[0]}
        while True:
            overlap=[i for i,c in enumerate(remaining) if any(v in V for v,_ in c)]
            if not overlap:break
            for i in reversed(overlap):
                d=remaining.pop(i);cs.append(d);V.update(v for v,_ in d)
        vs=tuple(sorted(V));ix={v:i for i,v in enumerate(vs)}
        G=a.encode(tuple(sorted(tuple(sorted((ix[v],b) for v,b in c)) for c in cs)))
        out.append((G,vs))
    return sorted(out)
def solve(G):
    C=a.parse(G)
    for w in itertools.product((0,1),repeat=a.width(C)):
        if a.verify(G,a.mark(w)):return w
    return None
def msg(G,R):return len(G).to_bytes(4,'big')+bytes(G)+R
cache={};raws=set();rowcover=neg=pos=rawbits=projs=0
def response(G):
    if G not in cache:
        w=solve(G)
        if w is None:
            R=rng.randbytes(24)
            cache[G]=('neg',R,sk.sign(msg(G,R)))
        else:cache[G]=('pos',w)
    return cache[G]
# Vary global wiring, multiplicities, high indices, and syntactic taut metadata.
for _ in range(400):
    s=rng.randrange(1,4);S=tuple(range(s));C=[];maxid=s-1
    for i in range(rng.randrange(1,7)):
        v=s+i*10+rng.randrange(0,8);maxid=max(maxid,v)
        j=rng.randrange(s);b=rng.randrange(2);kind=rng.randrange(4)
        # local one-variable component reads only one separator coordinate
        C.append(((j,b),(v,1)))
        if kind==0:C.append(((j,b),(v,0)))
        elif kind==1:C.append(((v,0),))
        elif kind==2:C.append(((v,1),))
        else:C.extend((C[-1],((v,0),(v,1))))
    C.append(((maxid+1,1),(maxid+1,0)))
    F=a.encode(tuple(C));raws.add(F);rawbits+=len(F)
    cover=[];found=None
    for bits in itertools.product((0,1),repeat=s):
        row=dict(zip(S,bits));cs=components(restrict(a.parse(F),row))
        answers=[(G,vs,response(G)) for G,vs in cs]
        bad=next(((G,vs,x) for G,vs,x in answers if x[0]=='neg'),None)
        if bad is None:
            w=[0]*a.width(a.parse(F))
            for v,b in row.items():w[v]=b
            for G,vs,x in answers:
                assert a.verify(G,a.mark(x[1]))
                for v,b in zip(vs,x[1]):w[v]=b
                projs+=1
            assert a.verify(F,a.mark(w));found=w
            # exact witness projection to each row component
            for G,vs in cs:assert a.verify(G,a.mark(tuple(w[v] for v in vs)))
            break
        G,vs,x=bad
        cover.append((bits,G,x[1],x[2]))
    if found is not None:pos+=1
    else:
        assert len(cover)==1<<s
        for bits,G,R,sig in cover:
            assert G in [h for h,vs in components(restrict(a.parse(F),dict(zip(S,bits))))]
            pk.verify(sig,msg(G,R))
            try:pk.verify(sig,msg(G,R+b'x'));assert False
            except InvalidSignature:pass
            rowcover+=1
        neg+=1
assert pos+neg==400
print(f'{len(raws)} distinct actual raw formulas, {rawbits} raw bits, {len(cache)} distinct local core keys; {pos} genuine glued SAT, {neg} negative row covers, {rowcover} verified signed rows, {projs} genuine core lifts')
