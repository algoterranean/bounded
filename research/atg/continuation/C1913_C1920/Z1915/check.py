"""Actual raw literal-switch provenance, affine pad neutralization, and
serialized native toy aliases. Not full self-loader or arbitrary W proof.
"""
from pathlib import Path
from itertools import product
from dataclasses import dataclass
from functools import lru_cache
import random,sys,importlib.util
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys1915',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
N=P.N;rng=random.Random(1915)
def norm(F):
    C=P.parse(F);first={}
    for c in C:
        for v,s in c:
            if v not in first:first[v]=s^1
    K=P.encode(tuple(tuple((v,s^first[v]) for v,s in c) for c in C))
    return K,tuple(first.get(j,0) for j in range(1+max((v for c in C for v,s in c),default=-1)))
def switch(F,m):
    return P.encode(tuple(tuple((v,s^m[v]) for v,s in c) for c in P.parse(F)))
def switw(w,m):
    if len(w)!=len(m)+1 or w[-1]!=1:return ()
    return P.mark(tuple(x^y for x,y in zip(w[:-1],m)))
K=[P.encode((((0,1),(1,1)),((0,0),(1,1)))),
   P.encode((((0,1),(1,1)),((0,1),(1,0)))),
   P.encode((((0,1),),((1,1),)))]
CW=[P.mark((0,1)),P.mark((1,0)),P.mark((1,1))]
assert all(P.verify(f,w) and norm(f)==(f,(0,0)) for f,w in zip(K,CW))
S=dict(raw_aliases=0,raw_witness_maps=0,raw_length_equal=0,pad_cases=0,pad_rank_checks=0,
       patch_cases=0,patch_repairs=0,raw_changes_before_patch=0,earlier_core_stability=0,
       alias_repeat_repairs=0,native_alias_runs=0,native_core_matches=0,native_steps=0,
       strict_switch_obstruction=0)
variants=[]
for i,f in enumerate(K):
    for m in product((0,1),repeat=2):
        g=switch(f,m);assert norm(g)==(f,m);assert len(g)==len(f)
        S['raw_aliases']+=1;S['raw_length_equal']+=1
        for w in product((0,1),repeat=2):
            x=P.mark(w);assert P.verify(g,x)==P.verify(f,switw(x,m));S['raw_witness_maps']+=1
        variants.append((i,m,g))
# Exact relative occurrence obstruction: one sign change may flip SAT.
a0=P.encode((((0,1),),((0,1),)))
a1=P.encode((((0,1),),((0,0),)))
assert norm(a0)[0]!=norm(a1)[0] and any(P.verify(a0,P.mark(x)) for x in product((0,1),repeat=1)) and not any(P.verify(a1,P.mark(x)) for x in product((0,1),repeat=1))
S['strict_switch_obstruction']+=1
# GF(2) affine padding right inverse. L and M are columns of normalized
# sign relative-occurrence contribution, not raw switch direction.
def solve(cols,target):
    B={}
    for j,x in enumerate(cols):
        c=1<<j
        while x:
            p=x.bit_length()-1
            if p in B:y,b=B[p];x^=y;c^=b
            else:B[p]=x,c;break
    x=target;c=0
    while x:
        p=x.bit_length()-1
        if p not in B:return None
        y,b=B[p];x^=y;c^=b
    return c
def lin(cols,x):
    y=0
    for j,c in enumerate(cols):
        if x>>j&1:y^=c
    return y
for _ in range(200):
    dim=rng.randrange(2,7);M=[rng.randrange(1<<dim) for _ in range(rng.randrange(1,5))]
    L=[rng.randrange(1<<dim) for _ in range(3)]
    R=[solve(M,x) for x in L]
    good=all(x is not None for x in R)
    brute=all(any(lin(M,z)==lin(L,r) for z in range(1<<len(M))) for r in range(8))
    assert good==brute;S['pad_rank_checks']+=1
    if good:
        for r in range(8):assert lin(L,r)^lin(M,lin(R,r))==0;S['pad_cases']+=1
# Actual raw source hybrid: hidden slots enter raw signs via global
# switches AND relative-occurrence bits cancelled by neutral padding.
@dataclass(frozen=True)
class Recipe:
    old:tuple
    late:int
def mask(p):return tuple(int(x is not None) for x in p)
def sourcecase(keys,challenge,r):
    # Every slot j has native unread pad z_j=r_j in this control. A
    # future slot's unneutralized contribution would XOR the second
    # occurrence's polarity; valid family cancels. Raw switch still
    # reads future r bits; earlier keys and full challenge fields may change.
    def raw(fi,i,pm,pad):
        base=P.parse(K[fi]);relative=0
        for j in range(i,r):relative^=pm[j]^pad[j]
        cc=[list(c) for c in base]
        if len(cc)>1 and cc[1]:v,s=cc[1][0];cc[1][0]=(v,s^relative)
        F=P.encode(tuple(tuple(c) for c in cc))
        m=(sum(pm[i:])%2, sum(pm[i::2])%2)
        return switch(F,m)
    @lru_cache(None)
    def run(p):
        pm=mask(p);pad=pm;signs=[];seen={};out=[]
        for i in range(r):
            pre=tuple(signs);fi=keys[pre,pm[:i]]
            F=raw(fi,i,pm,pad);k,m=norm(F);assert k==K[fi]
            actual=switw(CW[fi],m) if challenge[pre,pm] else ()
            if k in seen:h,cw=seen[k]
            else:
                h=i;cw=None
                if p[i] is not None:
                    old=run(p[i].old)[p[i].late]
                    cand=switw(old[2],norm(old[0])[1])
                    if P.verify(k,cand):cw=cand
                if cw is None:
                    for suffix in product((0,1),repeat=r-i):
                        guess=pm[:i]+suffix;FG=raw(fi,i,guess,guess);kg,mg=norm(FG)
                        assert kg==k
                        w=switw(CW[fi],mg) if challenge[pre,guess] else ()
                        cand=switw(w,mg)
                        if P.verify(k,cand):cw=cand;break
                seen[k]=(h,cw)
                assert not P.verify(F,actual) or cw is not None
            ans=None if cw is None else switw(cw,m)
            if ans is not None:assert P.verify(F,ans)
            signs.append(int(ans is not None));out.append((F,h,actual,cw,ans,int(ans is not None)))
        return tuple(out)
    p=(None,)*r;steps=0
    while True:
        old=run(p);fails=[j for j,(f,h,w,cw,ans,b) in enumerate(old) if not b and P.verify(f,w)]
        if not fails:return
        j=fails[0];h=old[j][1];assert h<j and old[h][-1]==0
        if old[j][0]!=old[h][0]:S['alias_repeat_repairs']+=1
        q=p[:h]+(Recipe(p,j),)+p[h+1:];new=run(q)
        for i in range(h):
            assert norm(old[i][0])[0]==norm(new[i][0])[0] and old[i][3]==new[i][3] and old[i][-1]==new[i][-1]
            S['earlier_core_stability']+=1;S['raw_changes_before_patch']+=int(old[i][0]!=new[i][0])
        assert norm(old[h][0])[0]==norm(new[h][0])[0] and new[h][-1]==1
        assert tuple(row[-1] for row in new)>tuple(row[-1] for row in old)
        steps+=1;S['patch_repairs']+=1;p=q;assert steps<=2**r-1
for _ in range(2000):
    r=4
    keys={(b,p):rng.randrange(len(K)) for i in range(r) for b in product((0,1),repeat=i) for p in product((0,1),repeat=i)}
    challenge={(b,p):int(rng.random()<0.10) for i in range(r) for b in product((0,1),repeat=i) for p in product((0,1),repeat=r)}
    sourcecase(keys,challenge,r);S['patch_cases']+=1
# Actual serialized native routing fixture: parse each raw alias via
# literal trie, initialize mask tape 1, shared physical core for each
# normalized key. Only core block patched. Core rows never inspect mask
# tape, and projected core removes its actual differing contents. Actual
# epilogue XORs canonical answer bits with stored mask.
trie=[{}];leaf={}
for vi,(i,m,f) in enumerate(variants):
    s=0
    for bit in f[:-1]:
        if bit not in trie[s]:trie[s][bit]=len(trie);trie.append({})
        s=trie[s][bit]
    leaf[s]=vi
base=len(trie);init=base;core=init+3*len(variants);epi=core+3*len(K);q=epi+4
def rows(patches):
    def row(s,a,w):
        def R(dst,im=1,wr0=None,wr1=None,m0=1,m1=1):
            ws=list(w)
            if wr0 is not None:ws[0]=wr0
            if wr1 is not None:ws[1]=wr1
            return N.Row(dst,tuple(ws)+(im,m0,m1,1,1,1))
        if s<base:
            if a==0:return R(0,im=2)
            if a==3:return R(init+3*leaf[s] if s in leaf else q+1)
            return R(trie[s][a-1],im=2) if a-1 in trie[s] else R(q+1)
        if s<core:
            vi,j=divmod(s-init,3);i,m,F=variants[vi]
            if j==0:return R(s+1,m1=2)
            return R(core+3*i if j==2 else s+1,wr1=1+m[j-1],m1=2)
        if s<epi:
            i,j=divmod(s-core,3)
            if j==0:return R(s+1,m0=2) if patches[i] else R(q+1)
            return R(epi if j==2 else s+1,wr0=1+CW[i][j-1],m0=2)
        j=s-epi
        if j<2:return R(s+1,m0=0,m1=0)
        assert j in (2,3)
        # Invalid symbols on unreachable states default; actual mask/output
        # bits always 1 or 2 in this epilogue.
        bit=(max(1,w[0])-1)^(max(1,w[1])-1)
        return R(q if j==3 else s+1,wr0=1+bit,m0=2,m1=2)
    return tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
def snap(M):return M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted(t.items())) for t in M.tapes)
def trace(rr,f):
    M=N.Machine(f[:-1],5,q,lambda s,a,w:rr[N.scan_index(s,a,w)])
    out=[snap(M)]
    while M.s<q:M.step();out.append(snap(M))
    return tuple(out)
def proj(t,i):
    # take actual core configurations and end-of-core first epilogue
    # config (or NO terminal), erase the documented immutable mask tape.
    s0=core+3*i;h=next(j for j,x in enumerate(t) if x[1]==s0)
    end=h
    while core<=t[end][1]<epi:end+=1
    return tuple((x[0],x[1],x[2],x[3][:1]+x[3][2:],x[4][:1]+x[4][2:]) for x in t[h:end+1])
for patch in ((0,0,0),(1,0,1)):
    rr=rows(patch);E=N.serialize(rr,q,5);assert N.parse(E,5)==(q,rr)
    ref={}
    for i,m,F in variants:
        t=trace(rr,F);S['native_alias_runs']+=1;S['native_steps']+=len(t)-1
        tr=proj(t,i)
        if i in ref:assert tr==ref[i];S['native_core_matches']+=1
        else:ref[i]=tr
        if patch[i]:
            assert t[-1][1]==q;tw=dict(t[-1][4][0]);w=P.mark(tuple(tw[x+1]-1 for x in range(2)))
            assert w==switw(CW[i],m) and P.verify(F,w)
        else:assert t[-1][1]==q+1
    del rr,E
print(S)
