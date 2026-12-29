"""Finite raw branch-menu global earliest-occurrence recipe repair.
Actual old Val on all keys/challenges; abstract verdict paths, not new native full record compiler.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
from dataclasses import dataclass
import hashlib,sys,importlib.util
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
F=[P.encode((((0,1),),)),P.encode((((0,0),),)),P.encode((((0,1),),((1,0),))),P.encode((((0,0),),((1,1),)))]
W=[P.mark((1,)),P.mark((0,)),P.mark((1,0)),P.mark((0,1))]
assert all(P.verify(f,w) for f,w in zip(F,W))
assert not any(P.verify(F[0],P.mark(a)) and P.verify(F[1],P.mark(a)) for a in product((0,1),repeat=1))
@dataclass(frozen=True)
class Recipe:
    old: tuple
    late: int

def val(f,w):return w is not None and P.verify(F[f],w)
def rnd(*args):return int.from_bytes(hashlib.sha256(repr(args).encode()).digest()[:8],'big')

def case(seed,r=3,K=2):
    paths=[p for i in range(1,r+1) for p in product(range(K),repeat=i)]
    num={p:i for i,p in enumerate(paths)};M=len(paths)
    # A parent's key menu depends on visible slots and its actual branch verdicts.
    def menu(parent,signs,visible):
        order=sorted(range(len(F)),key=lambda f:rnd(seed,'menu',parent,signs,visible,f))
        return tuple(order[:K])
    def deps(parent):return tuple(sorted(set(rnd(seed,'read',parent,j)%M for j in range(2))))
    def choose(parent,signs,full):
        bits=tuple((j,full[j]) for j in deps(parent))
        return rnd(seed,'sel',parent,signs,bits)%K, rnd(seed,'val',parent,signs,bits)%7==0
    @lru_cache(None)
    def run(p):
        pm=tuple(int(x is not None) for x in p)
        menus={():menu((),(),())};anc={():()};rows=[];seen={}
        for h,path in enumerate(paths):
            par=path[:-1];ordinal=path[-1];f=menus[par][ordinal];signs=anc[par]
            if f in seen: first,out=seen[f]
            else:
                first=h;out=None
                if p[h] is not None:
                    cand=actual(p[h].old)[p[h].late][2]
                    if val(f,cand):out=cand
                if out is None:
                    unread=[j for j in deps(par) if j>=h]
                    # Complete hidden values relevant to this challenge; unknown others unused.
                    for values in product((0,1),repeat=len(unread)):
                        guess=list(pm[:h])+[0]*(M-h)
                        for j,b in zip(unread,values):guess[j]=b
                        ix,ok=choose(par,signs,guess)
                        if menus[par][ix]==f and ok:
                            cand=W[f]
                            if val(f,cand):out=cand;break
                seen[f]=(h,out)
            sign=int(out is not None)
            if sign:assert val(f,out)
            rows.append((f,first,out,sign))
            anc[path]=signs+(sign,)
            if len(path)<r:
                menus[path]=menu(path,anc[path],pm[:h+1])
        return tuple(rows),menus,anc
    @lru_cache(None)
    def actual(p):
        rows,menus,anc=run(p);pm=tuple(int(x is not None) for x in p)
        path=();cur=[]
        for i in range(r):
            ix,ok=choose(path,anc[path],pm);f=menus[path][ix]
            path=path+(ix,);h=num[path];row=rows[h]
            assert row[0]==f
            w=W[f] if ok else ()
            # actual selected challenge covered at global first match
            if row[1]==h and val(f,w):assert row[-1]
            cur.append((h,f,w,row[1],row[-1]))
        return tuple(cur)
    p=(None,)*M;patches=[];cross=0
    while True:
        old=actual(p);bad=[i for i,(j,f,w,h,b) in enumerate(old) if not b and val(f,w)]
        if not bad:return M,patches,cross
        late=bad[0];j,f,w,h,b=old[late];assert h<j
        cross+=int(h not in {z[0] for z in old})
        rows=run(p)[0];new=p[:h]+(Recipe(p,late),)+p[h+1:];ss=run(new)[0]
        assert rows[:h]==ss[:h] and rows[h][0]==ss[h][0] and rows[h][-1]==0 and ss[h][-1]==1
        assert tuple(z[-1] for z in ss)>tuple(z[-1] for z in rows)
        patches.append(h);p=new;assert len(patches)<2**M

cases=patches=cross=backward=0;maxpatch=0
for seed in range(1500):
    M,js,c=case(seed);cases+=1;patches+=len(js);cross+=c;maxpatch=max(maxpatch,len(js))
    backward+=int(any(a>b for a,b in zip(js,js[1:])))
assert cross>0
print(f'raw finite-tree cases={cases}; global recipe patches={patches}; actual failures with counterfactual global first key={cross}; backward patches cases={backward}; maximum patches={maxpatch}; incompatible semantic menu keys=1')
