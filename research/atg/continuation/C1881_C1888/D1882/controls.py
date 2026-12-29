from pathlib import Path
import importlib.util,sys,itertools,random
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)

def names(F):return sorted({i for c in P.parse(F) for i,b in c})
def short_solver(F):
    C=P.parse(F);v=names(F);n=P.width(C)
    for a in itertools.product((0,1),repeat=len(v)):
        z=[0]*n
        for i,b in zip(v,a):z[i]=b
        w=P.mark(z)
        if P.verify(F,w):return w
    return None

rng=random.Random(1882)
Fs=[]
for _ in range(300):
    # Include sparse slot names; all assignment bits, including holes, remain marked.
    C=[tuple((rng.randrange(8),rng.randrange(2)) for _ in range(rng.randrange(6))) for _ in range(rng.randrange(6))]
    F=P.encode(C);Fs.append(F)
    w=short_solver(F);n=P.width(P.parse(F));r=len(names(F))
    assert (w is not None)==any(P.verify(F,P.mark(a)) for a in itertools.product((0,1),repeat=n))
    assert len(F)>=r*(r+1)//2

cases=failures=0
for _ in range(2000):
    cutoff=rng.randrange(0,8);cache={};first={};small={}
    # Actual raw keys and actual old witness verification; no simulated native histories.
    roster=rng.sample(Fs,5)
    for step in range(8):
        F=tuple(rng.choice(roster));n=P.width(P.parse(F));r=len(names(F))
        w=P.mark(tuple(rng.randrange(2) for _ in range(n)));valid=P.verify(F,w)
        if F not in cache:
            first[F]=(step,valid)
            small[F]=(r<=cutoff)
            cache[F]=short_solver(F) if small[F] else (w if valid else None)
        out=cache[F]
        if out is not None:assert P.verify(F,out)
        Q=out is not None or not valid
        if not Q:
            assert not small[F] and first[F][0]<step and not first[F][1]
            failures+=1
        cases+=1

# Conservative log-clock comparison for short search (constant overheads c=4,8).
# We deliberately check only eventually-large sample degrees, not exact compiler bound.
import math
resource=0
for d in (2**i for i in range(14,24)):
    for c in (4,8):
        for r in (0,1,2,10,math.isqrt(d),d//4,d):
            n=max(1,r*(r+1)//2)
            assert c*r+c*math.log2(n+math.log2(d)+2)<d*math.log2(n+2)
            resource+=1
print(f'raw sparse-width solver cases={len(Fs)}; actual raw chronology verdict cases={cases}; genuine repeated upgrade failures={failures}; eventual resource inequalities={resource}')
