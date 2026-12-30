from pathlib import Path
import importlib.util,sys,itertools,random
src=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("r1814_pinned",src)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
def norm(F):
    cs=A.parse(F); assert cs is not None
    ds=[]
    for c in cs:
        d=tuple(sorted(set(c)))
        if any((v,1-b) in d for v,b in d): continue
        if not d: return A.encode((((0,0),),((0,1),))),None
        ds.append(d)
    ds=sorted(set(ds))
    rem=set(v for c in ds for v,b in c); groups={}
    while rem:
        comp={min(rem)}
        while True:
            nxt=comp|{v for c in ds if any(u in comp for u,_ in c) for v,_ in c}
            if nxt==comp:break
            comp=nxt
        rem-=comp
        ids=tuple(sorted(comp)); ren={v:i for i,v in enumerate(ids)}
        shape=tuple(sorted(tuple((ren[v],b) for v,b in c) for c in ds if c[0][0] in comp))
        groups.setdefault(shape,[]).append(ids)
    out=[]; order=[]; off=0
    for shape, reps in sorted(groups.items()):
        out.extend(tuple((off+v,b) for v,b in c) for c in shape)
        order.append((off,reps)); off += len(reps[0])
    return A.encode(tuple(out)),order
def project(F,w,layout):
    assert A.verify(F,w)
    bits=A.unmark(w);u=[]
    for _,reps in layout:u.extend(bits[v] for v in reps[0])
    return A.mark(tuple(u))
def lift(F,u,layout):
    bits=A.unmark(u);w=[0]*A.width(A.parse(F))
    for off,reps in layout:
        for ids in reps:
            for i,v in enumerate(ids):w[v]=bits[off+i]
    return A.mark(tuple(w))
rng=random.Random(1814)
aliases=projections=lifts=rawbits=0
shapes=[(((0,1),(1,1)),((0,0),(1,1))),(((0,0),),((0,1),)),(((0,1),(1,0)),((0,0),(1,1))),()]
for C in shapes:
    base=A.encode(C); G,_=norm(base)
    for _ in range(60):
        copies=rng.randrange(1,4); cs=[]; off=0
        for _ in range(copies):
            for c in C:
                d=list((off+v,b) for v,b in c)
                rng.shuffle(d);cs.extend([tuple(d)]*rng.randrange(1,3))
            off+=A.width(C)
        cs.extend([((off,0),(off,1))]*rng.randrange(0,4));rng.shuffle(cs)
        F=A.encode(tuple(cs)); H,layout=norm(F)
        assert H==G
        aliases+=1;rawbits+=len(F)
        for w in itertools.product((0,1),repeat=A.width(A.parse(F))):
            ww=A.mark(w)
            if A.verify(F,ww):
                assert A.verify(G,project(F,ww,layout));projections+=1
        for w in itertools.product((0,1),repeat=A.width(A.parse(G))):
            ww=A.mark(w)
            if A.verify(G,ww):
                assert A.verify(F,lift(F,ww,layout));lifts+=1
# Large real raw alias variation: all one normalized key, no cache raw identity.
C=shapes[0]; G,_=norm(A.encode(C)); distinct=set(); cache={}
for i in range(1,61):
    F=A.encode(tuple(tuple((v+2*j,b) for v,b in c) for j in range(i) for c in C))
    H,L=norm(F); assert H==G
    distinct.add(F);cache.setdefault(H,A.mark((0,1)))
    assert A.verify(F,lift(F,cache[H],L))
    rawbits+=len(F)
assert len(distinct)==60 and len(cache)==1
# Actual checked ER receipts: simple repeated components use Boolean circuit maps,
# build F(w) & not G(P(w)) with pinned builder and resolution checker.
def counter(F,G,outputs):
    fc=A.parse(F);gc=A.parse(G);n=A.width(fc)
    B=A.Builder(n,fc)
    dis=[B.lorall([outputs[v] if b else -outputs[v] for v,b in c]) for c in gc]
    B.C.append(frozenset((-B.landall(dis),)))
    pr=A.resprove(B.n,B.C); assert pr is not None and A.check_er(B.n,B.C,pr)
    return len(pr)
receipts=0
for C in [shapes[0],shapes[2]]:
    G=A.encode(C)
    for i in range(1,4):
        F=A.encode(tuple(tuple((v+2*j,b) for v,b in c) for j in range(i) for c in C))
        receipts+=counter(F,G,[1,2]); receipts+=counter(G,F,[1,2]*i)
print(f'actual-aliases={aliases+len(distinct)} projections={projections} lifts={lifts} raw-bits={rawbits} cache-keys={len(cache)} checked-ER-steps={receipts}')
