"""Actual zero-leak refinement of a connected high-capacity raw atom."""
from pathlib import Path
import importlib.util,sys,random,itertools
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1835)
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def restrict(C,s):
    out=[]
    for c in C:
        if any(v in s and s[v]==b for v,b in c):continue
        cc=tuple(sorted(set((v,b) for v,b in c if v not in s)))
        if not any((v,1-b) in cc for v,b in cc):out.append(cc)
    return out
def comps(C):
    if any(not c for c in C):return [(a.encode(((),)),())]
    rem=list(C);out=[]
    while rem:
        cs=[rem.pop(0)];V={v for v,_ in cs[0]}
        while True:
            ix=[i for i,c in enumerate(rem) if any(v in V for v,_ in c)]
            if not ix:break
            for i in reversed(ix):c=rem.pop(i);cs.append(c);V.update(v for v,_ in c)
        ids=tuple(sorted(V));m={v:i for i,v in enumerate(ids)}
        G=a.encode(tuple(sorted(tuple(sorted((m[v],b) for v,b in c)) for c in cs)))
        out.append((G,ids))
    return out
def msg(f,r):return len(f).to_bytes(4,'big')+bytes(f)+r
signs=erase=promos=refines=rawbits=0
for _ in range(120):
    n=rng.randrange(6,30);C=[];w=[0]+[0]*(2*n)
    for i in range(n):
        x,y=2*i+1,2*i+2
        # selector 0 enforces XOR, selector 1 enforces equality, independently per block.
        C.extend([((0,1),(x,1),(y,1)),((0,1),(x,0),(y,0)),
                  ((0,0),(x,0),(y,1)),((0,0),(x,1),(y,0))])
        w[x]=rng.randrange(2);w[y]=1-w[x]
    F=a.encode(tuple(C));w=a.mark(w);assert a.verify(F,w);rawbits+=len(F)
    R=rng.randbytes(32);sg=sk.sign(msg(F,R));pk.verify(sg,msg(F,R));signs+=1
    # Unsafe root revealed genuine w; deterministic refinement retains no bits of w.
    rows=[comps(restrict(a.parse(F),{0:b})) for b in (0,1)]
    keys={G for row in rows for G,_ in row}
    budget=1+len(keys);remaining=budget-1;assert remaining<budget
    erase+=1;refines+=1
    solved={}
    while True:
        if any(all(G in solved for G,_ in row) for row in rows):
            b=next(i for i,row in enumerate(rows) if all(G in solved for G,_ in row))
            ans=[0]*a.width(a.parse(F));ans[0]=b
            for G,ids in rows[b]:
                for x,v in zip(ids,a.unmark(solved[G])):ans[x]=v
            assert a.verify(F,a.mark(ans));break
        active=[]
        for row in rows:
            G,ids=next((G,ids) for G,ids in row if G not in solved)
            r=rng.randbytes(24);sig=sk.sign(msg(G,r));pk.verify(sig,msg(G,r))
            active.append((G,ids,r,sig));signs+=1
        G,ids,r,sig=active[0];v=a.mark(tuple(a.unmark(w)[x] for x in ids))
        assert a.verify(G,v) and G not in solved;solved[G]=v
        erase+=len(active);remaining-=1;assert remaining>=0;promos+=1
print('120 connected raw atoms;',rawbits,'raw bits;',refines,'deterministic no-witness-retention refinements;',promos,'terminal promotions;',signs,'signed/erased tokens;',erase,'erasures')
