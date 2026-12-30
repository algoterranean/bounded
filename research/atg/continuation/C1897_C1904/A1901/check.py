from pathlib import Path
import importlib.util,sys,itertools,random,os
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1901)
parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def gate(vs,f):
    return [tuple((v,1-b) for v,b in zip(vs,row)) for row in A(len(vs)) if row[-1]!=f(*row[:-1])]
def restrict(F,p):return make(parse(F)+tuple(((i,b),) for i,b in enumerate(p)))
def less(F,w):
    n=len(w);C=list(parse(F));C.append(tuple((n+i,1) for i in range(n)))
    for i,b in enumerate(w):
        if b==0:C.append(((n+i,0),));continue
        C.append(((n+i,0),(i,0)))
        C.extend(((n+i,0),(j,w[j])) for j in range(i))
    return make(C)
def liftless(z,w):
    i=next(i for i,(a,b) in enumerate(zip(z,w)) if a!=b)
    assert z<w
    return z+tuple(int(j==i) for j in range(len(w)))

def fixture(secret,order):
    # early field labels y0,y1,y2, private x0,x1,x2; actual raw coords permuted.
    pos={label:i for i,label in enumerate(order)}
    C=[]
    for j in range(3):
        y,x=pos[j],pos[j+3]
        C.append(((y,0),(x,secret[j])))
        C.append(((y,1),(x,0)))
    C.extend(gate((pos[1],pos[2],6),lambda a,b:a&b))
    C.extend(gate((pos[0],6,7),lambda a,b:a|b));C.append(((7,1),))
    F=make(C)
    def build(y):
        early=tuple(y[i] if i<3 else y[i-3]&secret[i-3] for i in order)
        return early+(y[1]&y[2],y[0]|(y[1]&y[2]))
    return F,pos,build

def optimize_prefix(secret,order,hidden,p,build):
    fixed={i:0 for i in hidden}
    # after raw early block all selectors/slots fixed; derive final gate bits.
    for lab,b in zip(order,p):
        if lab>=3 and secret[lab-3]==0:
            if b:return None
            continue
        i=lab%3
        if i in fixed and fixed[i]!=b:return None
        fixed[i]=b
    a=tuple(fixed.get(i,1) for i in range(3))
    if not (a[0] or (a[1]&a[2])):return None
    w=build(a)
    if w[:len(p)]!=p:return None
    return w

def pack(*xs):return b''.join(len(x).to_bytes(4,'big')+x for x in xs)
child=Ed25519PrivateKey.generate();master=Ed25519PrivateKey.generate()
log={}
def issue(F):
    R=os.urandom(16);s=child.sign(pack(bytes(F),R));t=master.sign(pack(b'fixture K',bytes(F),R,s))
    child.public_key().verify(s,pack(bytes(F),R));master.public_key().verify(t,pack(b'fixture K',bytes(F),R,s))
    log[(F,R)]=len(log);return (R,s,t)
def implication(A,B,m):
    src=[set(c) for c in parse(A)]
    for c in parse(B):
        out=set();taut=False
        for v,b in c:
            x,sign=m[v]
            if x is None:
                if sign==b:taut=True;break
            else:
                lit=(x,int(sign==b))
                if (lit[0],1-lit[1]) in out:taut=True;break
                out.add(lit)
        if not taut and not any(cl<=out for cl in src):return False
    return True

fixtures=branches=neg=mins=projections=maps=reject=negative=0
for _ in range(120):
    secret=tuple(rng.randrange(2) for i in range(3));order=list(range(6));rng.shuffle(order)
    hidden={i for i in range(3) if rng.randrange(2)}
    F,pos,build=fixture(secret,order);fixtures+=1
    ambient=[w for w in A(8) if val(F,w)]
    allowed=[w for w in ambient if not any(w[pos[i]] for i in hidden)]
    # literal implication between two arbitrary permutations of same source
    V,vpos,_=fixture(secret,list(range(6)))
    m={i:(order[i],1) for i in range(6)};m.update({6:(6,1),7:(7,1)})
    # map F assignments to V: V coords labels, retrieve actual F coords
    inv={i:(pos[i],1) for i in range(6)};inv.update({6:(6,1),7:(7,1)})
    assert implication(F,V,inv) and implication(V,F,m);maps+=2
    bad=dict(inv);bad[7]=(None,0)
    assert not implication(F,V,bad);reject+=1
    w=optimize_prefix(secret,order,hidden,(),build)
    assert bool(w is not None)==bool(allowed)
    # Original protected child tokens.
    G={i:make((((0,secret[i]),),)) for i in hidden};gt={i:issue(g) for i,g in G.items()}
    if w is None:
        t=issue(F);negative+=1
        for z in ambient:
            i=next(i for i in hidden if z[pos[i]])
            assert val(G[i],(z[pos[i+3]],));assert log[(G[i],gt[i][0])]<log[(F,t[0])];projections+=1
        continue
    p=();records={}
    for i in range(8):
        trial=p+(0,);B=restrict(F,trial);z=optimize_prefix(secret,order,hidden,trial,build)
        expect=[w for w in allowed if w[:len(trial)]==trial]
        assert (z is not None)==bool(expect);branches+=1
        if z is not None:assert val(B,z);p=trial;w=z
        else:
            t=issue(B);records[i]=(B,t);neg+=1;p=p+(1,)
            assert w[:len(p)]==p and val(F,w)
            for z in ambient:
                if val(B,z):
                    j=next(j for j in hidden if z[pos[j]])
                    assert val(G[j],(z[pos[j+3]],));assert log[(G[j],gt[j][0])]<log[(B,t[0])];projections+=1
    assert p==min(allowed)
    H=less(F,p);t=issue(H);mins+=1
    for z in ambient:
        if z<p:
            assert val(H,liftless(z,p));i=next(i for i,(a,b) in enumerate(zip(z,p)) if a!=b)
            B,u=records[i];assert val(B,z) and log[(B,u[0])]<log[(H,t[0])];projections+=1
print(f'{fixtures} raw permuted fixtures, {branches} greedy branches, {neg} directly signed rejected restrictions, {mins} MIN, {negative} NEG')
print(f'{projections} exact backward witness/ordinal controls, {maps} checked literal maps, {reject} false map rejects, {len(log)} real signed child/master pairs')
print('Toy raw compounds and reflection framing check structure only, not full production K or cryptographic hardness.')
