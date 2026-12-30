"""Finite raw-CNF causal key projection with challenge-only future-slot visibility.
Actual old raw Val; no simulated physical native trace or general compiler.
"""
from pathlib import Path
from itertools import product
from dataclasses import dataclass
from functools import lru_cache
import random,sys,importlib.util
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
F=[P.encode((((0,1),),)),P.encode((((0,0),),)),P.encode((((0,1),),((1,0),)))]
W=[P.mark((1,)),P.mark((0,)),P.mark((1,0))]
assert all(P.verify(f,w) for f,w in zip(F,W))

@dataclass(frozen=True)
class Recipe:
    old:tuple
    late:int

def mask(p):return tuple(int(x is not None) for x in p)

def run_case(keys,challenges,r):
    # Key is causal-visible; challenge can inspect ENTIRE literal slot mask.
    @lru_cache(None)
    def run(p):
        pm=mask(p);sg=[];seen={};rows=[]
        for i in range(r):
            pref=tuple(sg)
            fi=keys[(pref,pm[:i])];f=F[fi]
            actual=W[fi] if challenges[(pref,pm)] else ()
            if fi in seen:h,out=seen[fi]
            else:
                h=i;out=None
                if p[i] is not None:
                    cand=run(p[i].old)[p[i].late][2]
                    if P.verify(f,cand):out=cand
                # Finite decoder slice: guess possible invisible future bits; deterministic order.
                if out is None:
                    for future in product((0,1),repeat=r-i):
                        guessed=pm[:i]+future
                        cand=W[fi] if challenges[(pref,guessed)] else ()
                        if P.verify(f,cand):out=cand;break
                seen[fi]=(h,out)
                assert not P.verify(f,actual) or out is not None
            if out is not None:assert P.verify(f,out)
            sg.append(int(out is not None));rows.append((fi,h,actual,out,int(out is not None)))
        return tuple(rows)
    p=(None,)*r;patches=[];changed_challenge=0
    while True:
        old=run(p);fails=[j for j,(fi,h,w,out,s) in enumerate(old) if not s and P.verify(F[fi],w)]
        if not fails:return patches,changed_challenge
        j=fails[0];fi,h,w,out,s=old[j]
        assert h<j and old[h][-1]==0
        new=p[:h]+(Recipe(p,j),)+p[h+1:];tt=run(new)
        # Exact keys and actual deterministic output history unchanged before h,
        # despite potentially changed actual challenge bytes.
        for i in range(h):
            assert old[i][:2]==tt[i][:2] and old[i][3:]==tt[i][3:]
            changed_challenge+=int(old[i][2]!=tt[i][2])
        assert old[h][0]==tt[h][0] and tt[h][-1]==1
        assert tuple(row[-1] for row in tt)>tuple(row[-1] for row in old)
        patches.append(h);p=new
        assert len(patches)<=2**r-1

rng=random.Random(1906);tests=patches=back=changed=0
for _ in range(3000):
    r=4
    keys={(b,p):rng.randrange(len(F)) for i in range(r) for b in product((0,1),repeat=i) for p in product((0,1),repeat=i)}
    # Sparse valid challenges make late failures nontrivial, unlike always-positive menus.
    challenges={(b,m):int(rng.random()<0.10) for i in range(r) for b in product((0,1),repeat=i) for m in product((0,1),repeat=r)}
    js,c=run_case(keys,challenges,r)
    tests+=1;patches+=len(js);changed+=c
    back+=int(any(a>b for a,b in zip(js,js[1:])))
assert patches>0 and changed>0
# Strict weakening witness: same raw key, different first challenge, identical candidate pool.
f=F[0];valid=W[0];bad=()
assert P.verify(f,valid) and not P.verify(f,bad)
ch=lambda future:valid if future else bad
assert ch(0)!=ch(1) and next(w for w in map(ch,(0,1)) if P.verify(f,w))==valid
print(f'raw source cases={tests}; recipe repairs={patches}; backward-slot examples={back}; changed earlier challenge fields with identical key/verdict/witness={changed}; strict key-only example=1')
# Provenance obstruction for bundling possible invisible code fillings.
# Selector s is slot 0, original input x slot 1; s=0 activates x, s=1 activates not x.
OR=P.encode((((0,1),(1,1)),((0,0),(1,0))))
assert P.verify(OR,P.mark((0,1))) and not P.verify(F[1],P.mark((1,)))
# Conjunction even with disjoint copies fails if any alternative is UNSAT.
AND=P.encode((((0,1),),((1,1),),((1,0),)))
assert P.verify(F[0],P.mark((1,))) and not any(P.verify(AND,P.mark(a)) for a in product((0,1),repeat=2))
print('genuine raw bundling provenance counterexamples=2')
