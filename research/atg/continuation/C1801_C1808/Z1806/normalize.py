"""Actual ordered raw witness normalization and range checks."""
import importlib.util,sys,random,itertools,math
from pathlib import Path
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1806)
def prep(F):
    C=a.parse(F);assert C is not None
    clauses=[]
    for c in C:
        d=tuple(sorted(set(c)))
        if any((v,1-s) in d for v,s in d):continue
        if d not in clauses:clauses.append(d)
    # deterministic unit/pure elimination, independent of incoming witness
    fixed={}
    while True:
        if any(not c for c in clauses):return None
        units=sorted(c[0] for c in clauses if len(c)==1)
        literals={l for c in clauses for l in c}
        pure=sorted((v,s) for v,s in literals if (v,1-s) not in literals)
        if not units and not pure:break
        v,s=(units or pure)[0]
        fixed[v]=s
        clauses=[tuple(l for l in c if l!=(v,1-s)) for c in clauses if (v,s) not in c]
    return clauses,fixed
def normalize(F,w):
    assert a.verify(F,w)
    C,fx=prep(F)
    dense=list(a.unmark(w))
    out=[0]*len(dense)
    for v,s in fx.items():out[v]=s
    for c in C:
        v,s=next((v,s) for v,s in c if dense[v]==s)
        out[v]=s
    t=a.mark(out);assert a.verify(F,t);return t
forms=pos=states=rawbits=0
for _ in range(500):
    n=rng.randrange(1,9)
    C=[]
    for i in range(rng.randrange(1,13)):
        C.append(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,5))))
    C.append(((n-1,0),(n-1,1))) # padding width explicit
    F=a.encode(tuple(C));assert a.parse(F)==tuple(C);rawbits+=len(F)
    pool=set()
    for x in itertools.product((0,1),repeat=n):
        w=a.mark(x)
        if a.verify(F,w):pool.add(normalize(F,w));pos+=1
    if pool:
        D,fx=prep(F);active={v for c in D for v,s in c};d=len(active)
        assert len(pool)<=min(1<<d,math.prod(map(len,D)))
        assert 3*d*(d+1)<=2*len(F)
        states+=len(pool)
    forms+=1
# Wide harmless padding with actual native marked words.
F=a.encode((((0,1),),((4095,0),(4095,1))))
a1=a.mark([1]+[1]*4095);a2=a.mark([1]+[0]*4095)
assert normalize(F,a1)==normalize(F,a2)==a2
print(forms,'actual raw formulas;',pos,'genuine witnesses;',states,'normalized states;',rawbits,'raw bits')
print('wide padding check:',len(F),'raw bits, 4096 witness bits, 1 normalized output')
