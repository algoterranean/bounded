"""Actual finite native totalized exhaustive source: NO with witness, YES on exhaustion.
Fixed small raw formula clause evaluator compiled into rows; no host SAT callback.
"""
from pathlib import Path
from itertools import product
import importlib.util,sys,random
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
N=P.N

def bits(x,n):return tuple((x>>j)&1 for j in range(n))
def compile_exhaust(F):
    C=P.parse(F);n=P.width(C);Nn=1<<n
    keys=[('start',)] + [('candidate',x) for x in range(Nn)]
    keys += [('test',x,i,j,ok) for x in range(Nn) for i,c in enumerate(C) for j in range(len(c)+1) for ok in (0,1)]
    keys += [('emit',x,j) for x in range(Nn) for j in range(n+1)]
    ids={s:i for i,s in enumerate(keys)};q=len(keys)
    def row(s,a,w):
        tag,*args=keys[s]
        def R(dst,write=None,move=1):
            ws=list(w)
            if write is not None:ws[0]=write
            dest=q if dst=='YES' else q+1 if dst=='NO' else ids[dst]
            return N.Row(dest,tuple(ws)+(1,move,1,1,1,1))
        def nxt(x):return 'YES' if x+1==Nn else ('candidate',x+1)
        if tag=='start':return R(('candidate',0))
        if tag=='candidate':
            x=args[0]
            if not C:return R(('emit',x,0),move=2)
            return R(('test',x,0,0,0))
        if tag=='test':
            x,i,j,ok=args;c=C[i]
            if j==len(c):
                if not ok:return R(nxt(x))
                return R(('emit',x,0),move=2) if i+1==len(C) else R(('test',x,i+1,0,0))
            v,b=c[j];return R(('test',x,i,j+1,int(bool(ok) or bits(x,n)[v]==b)))
        if tag=='emit':
            x,j=args
            if j==n:return R('NO')
            return R(('emit',x,j+1),write=1+bits(x,n)[j],move=2)
        raise AssertionError
    rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
    E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
    return E,rows,q,keys,n

def snap(M):return M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted(t.items())) for t in M.tapes)
def run(F,rows,q):
    M=N.Machine(F[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    rec=[snap(M)]
    while M.s<q:M.step();rec.append(snap(M))
    return tuple(rec)

fixtures=[(),((),),(((0,1),),),(((0,1),),((0,0),)),(((1,1),(0,0)),((0,1),)),(((1,1),),((1,0),))]
for seed in range(3):
    rng=random.Random(seed)
    fixtures.append(tuple(tuple((rng.randrange(2),rng.randrange(2)) for _ in range(rng.randrange(1,3))) for _ in range(3)))
rows_checked=no_with_w=yes_exhaust=0
for C in fixtures:
    F=P.encode(C);E,rows,q,keys,n=compile_exhaust(F)
    rec=run(F,rows,q);assert rec==run(F,rows,q)
    rows_checked+=len(rec)-1
    actual=[x for x in range(1<<n) if P.verify(F,P.mark(bits(x,n)))]
    visits=[keys[s][1] for _,s,*_ in rec if s<q and keys[s][0]=='candidate']
    if actual:
        assert rec[-1][1]==q+1 and visits==list(range(actual[0]+1))
        cells=dict(rec[-1][4][0]);w=P.mark(tuple(cells[j+1]-1 for j in range(n)))
        assert P.verify(F,w) and not P.verify(F,())
        no_with_w+=1
    else:
        assert rec[-1][1]==q and visits==list(range(1<<n))
        assert not any(P.verify(F,P.mark(bits(x,n))) for x in visits)
        yes_exhaust+=1
# Binary-index mapping and standard clock estimates (illustrative constants).
idx=budget=0
for k in range(9):
    for x in product((0,1),repeat=k):
        b='1'+''.join(map(str,x));m=int(b,2)
        assert tuple(map(int,bin(m)[3:]))==x;idx+=1
for m in (64,256,1024,4096,16384):
    for factor in (1,4):
        v=m*factor;L=v*v;ell=(L+2).bit_length()-1;d=(8*v+ell-1)//ell+8
        # log time upper bound 4v+4log L, conservative physical cap comparison
        assert 4*v+4*(L+2).bit_length()<d*ell
        budget+=1
print(f'actual totalized native runs={len(fixtures)}; local transition rows={rows_checked}; NO with valid work witness={no_with_w}; YES exhaustive no-witness={yes_exhaust}; compact index inversions={idx}; clock samples={budget}')
