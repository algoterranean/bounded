from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1965);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
# Sparse GF(2) Boolean quotient polys: set of square-free monomial masks.
ONE={0};ZERO=set()
def add(a,b):return a^b
def mul(a,b):
    c=set()
    for x in a:
        for y in b:
            z=x|y
            if z in c:c.remove(z)
            else:c.add(z)
    return c
def var(i):return {1<<i}
def prod(ps):
    r=ONE
    for p in ps:r=mul(r,p)
    return r
def peval(p,row):
    mask=sum(int(b)<<i for i,b in enumerate(row))
    return sum((m&mask)==m for m in p)%2
def violation(c,mp):
    return prod(mp[i] if b==0 else add(ONE,mp[i]) for i,b in c)
def excludes(row,scope=None):
    if scope is None:scope=range(len(row))
    return tuple((i,1-b) for i,b in zip(scope,row))
def root(secret):
    return make(tuple(excludes(w) for w in A(2) if w!=secret))
def bool_map(w):return (w[0]^w[1],w[2]&w[3])
maps=[add(var(0),var(1)),mul(var(2),var(3))]
mpraw=[var(i) for i in range(4)]

def compile_local(F,G):
    actual=set(parse(F));certs=[]
    for clause in parse(G):
        lhs=violation(clause,maps)
        rhs=ZERO;terms=[]
        for row in A(4):
            if peval(lhs,row):
                # Pick a real source clause all of whose literals reject row.
                options=[c for c in actual if all(row[i]!=b for i,b in c)]
                if not options:raise ValueError('missing row cover')
                c=min(options,key=lambda z:(len(z),z))
                vs={i for i,b in c}
                a=prod(var(i) if row[i] else add(ONE,var(i)) for i in range(4) if i not in vs)
                rhs=add(rhs,mul(a,violation(c,mpraw)));terms.append((c,a))
        assert lhs==rhs
        certs.append((clause,terms,lhs))
    return certs
def verify_local(F,certs):
    actual=set(parse(F))
    for c,terms,lhs in certs:
        if lhs!=violation(c,maps):return False
        r=ZERO
        for cl,a in terms:
            if cl not in actual:return False
            r=add(r,mul(a,violation(cl,mpraw)))
        if r!=lhs:return False
    return True

fixtures=identities=rows=proj=reject=lines=0
for _ in range(70):
    secret=tuple(rng.randrange(2) for _ in range(2));G=root(secret)
    bad=[w for w in A(4) if bool_map(w)!=secret]
    C=[excludes(w) for w in bad]
    C+= [((i,0),(i,1)) for i in range(4)]
    F=make(C);cert=compile_local(F,G);assert verify_local(F,cert)
    fixtures+=1;identities+=len(cert)
    for w in A(4):
        rows+=1
        if val(F,w):assert val(G,bool_map(w));proj+=1
    broken=make(C[1:])
    assert not verify_local(broken,cert)
    try:compile_local(broken,G)
    except ValueError:reject+=1
    else:raise AssertionError('missing row accepted')
    clause,terms,lhs=cert[0]
    if terms:
        broken_cert=list(cert);broken_cert[0]=(clause,terms[1:],lhs)
        assert not verify_local(F,broken_cert);reject+=1
# Actual relative refutation example: F unit y=1, map z=y, sealed target unit z=1,
# avoid valid z=0. Boolean polynomial premises y+1, z+y, z. Sum yields 1.
F=make((((0,1),),));G=make((((0,1),),))
P=[violation(parse(F)[0],[var(0)]),add(var(1),var(0)),var(1)]
proof=[('ax',0,P[0]),('ax',1,P[1]),('ax',2,P[2]),
       ('sum',(0,1),add(P[0],P[1])),('sum',(3,2),ONE)]
def verify_pc(pr):
    prev=[]
    for op,j,p in pr:
        if op=='ax':
            if p!=P[j]:return False
        else:
            a,b=j
            if a>=len(prev) or b>=len(prev) or p!=add(prev[a],prev[b]):return False
        prev.append(p)
    return prev[-1]==ONE
assert verify_pc(proof);lines=len(proof)
broken=list(proof);broken[-1]=('sum',(3,2),ZERO);assert not verify_pc(broken);reject+=1
for y in A(1):
    if val(F,y):assert val(G,y)
print(f'{fixtures} actual nonlinear raw transport fixtures, {identities} exact sparse Boolean ideal identities, {rows} complete assignments, {proj} genuine sealed-witness projections')
print(f'{reject} corrupted/missing clause or proof rejects, {lines} checked algebraic relative refutation lines')
print('Finite raw algebraic controls only, not full native verifier execution or cryptographic/model-theoretic proof.')
