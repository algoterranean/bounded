"""Actual native reserved-row locality and finite same-key lexicographic recipe refinement.
Native toy trie is a fixed routing fixture, NOT a complete self-loader compiler.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
from dataclasses import dataclass
import importlib.util,sys,random
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
N=P.N
F=[P.encode((((0,1),),)),P.encode((((0,0),),)),P.encode((((0,1),),((1,0),)))]
W=[P.mark((1,)),P.mark((0,)),P.mark((1,0))]
assert all(P.verify(f,w) for f,w in zip(F,W))

# Actual native fixed trie into distinct reserved state blocks.
trie=[{}];leaf={}
for i,f in enumerate(F):
    s=0
    for bit in f[:-1]:
        if bit not in trie[s]:trie[s][bit]=len(trie);trie.append({})
        s=trie[s][bit]
    leaf[s]=i
S=len(trie);q=S+3*len(F)
def native_rows(patches):
    def row(s,a,w):
        def R(dst,im=1,wr=None,wm=1):
            ws=list(w)
            if wr is not None:ws[0]=wr
            return N.Row(dst,tuple(ws)+(im,wm,1,1,1,1))
        if s<S:
            if a==0:return R(0,im=2)
            if a==3:return R(S+3*leaf[s] if s in leaf else q+1)
            return R(trie[s][a-1],im=2) if a-1 in trie[s] else R(q+1)
        i,j=divmod(s-S,3);witness=W[i][:-1]
        if j==0:return R(s+1,wm=2) if patches[i] else R(q+1)
        if j<=len(witness):return R(q if j==len(witness) else s+1,wr=1+witness[j-1],wm=2)
        return R(q+1)
    return tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
def snap(M):return M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted(t.items())) for t in M.tapes)
def trace(rows,f):
    M=N.Machine(f[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    out=[snap(M)]
    while M.s<q:M.step();out.append(snap(M))
    return tuple(out)
base=native_rows((0,0,0));baseE=N.serialize(base,q,5);assert N.parse(baseE,5)==(q,base)
base_traces=[trace(base,f) for f in F]
native=locality=0;steps=0
for i in range(3):
    p=[0]*3;p[i]=1;r=native_rows(p);E=N.serialize(r,q,5);assert N.parse(E,5)==(q,r)
    diff={j//972 for j,(a,b) in enumerate(zip(base,r)) if a!=b}
    assert diff=={S+3*i}
    for j,f in enumerate(F):
        t=trace(r,f);native+=1;steps+=len(t)-1
        if i!=j:
            assert t==base_traces[j];locality+=1
        else:
            assert t[-1][1]==q
            tw=dict(t[-1][4][0]);a=P.mark(tuple(tw[k+1]-1 for k in range(len(W[i])-1)))
            assert a==W[i] and P.verify(f,a)

# Source oracle simulation: actual raw keys, exact Val; prior verdict-only source term.
# A compact recipe references an older patch vector and its actual late ordinal.
@dataclass(frozen=True)
class Recipe:
    old:tuple
    j:int

def refinement(src,r):
    @lru_cache(None)
    def run(p):
        signs=[];rr=[];seen={}
        for i in range(r):
            fi,valid=src[tuple(signs)]
            f=F[fi];w=W[fi] if valid else ()
            if fi in seen: h,answer=seen[fi]
            else:
                h=i;answer=None
                if p[i] is not None:
                    old=run(p[i].old);cand=old[p[i].j][2]
                    if P.verify(f,cand):answer=cand
                if answer is None and P.verify(f,w):answer=w
                seen[fi]=(h,answer)
            b=answer is not None
            if b:assert P.verify(f,answer)
            signs.append(int(b));rr.append((fi,h,w,int(b),P.verify(f,w)))
        return tuple(rr)
    p=(None,)*r;history=[]
    while True:
        rr=run(p);bits=tuple(row[3] for row in rr)
        fails=[i for i,row in enumerate(rr) if not row[3] and row[4]]
        if not fails:return len(history),history
        j=fails[0];h=rr[j][1]
        assert h<j and not rr[h][4]
        new=p[:h]+(Recipe(p,j),)+p[h+1:];ss=run(new);newbits=tuple(row[3] for row in ss)
        assert rr[:h]==ss[:h] and rr[h][0]==ss[h][0] and bits[h]==0 and newbits[h]==1
        assert newbits>bits
        history.append(h);p=new
        assert len(history)<=2**r-1

rng=random.Random(1898);tests=patches=backward=0;mx=0
for _ in range(2000):
    r=4;src={b:(rng.randrange(len(F)),rng.randrange(2)) for i in range(r) for b in product((0,1),repeat=i)}
    k,js=refinement(src,r);tests+=1;patches+=k;mx=max(mx,k)
    backward+=int(any(a>b for a,b in zip(js,js[1:])))
assert backward>0
print(f'actual native patch runs={native}; identical unaffected histories={locality}; genuine local rows={steps}; finite raw source cases={tests}; recipe patches={patches}; max patches={mx}; backward-slot examples={backward}')
