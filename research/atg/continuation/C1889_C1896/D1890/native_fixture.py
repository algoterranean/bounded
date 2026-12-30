"""Actual tiny five-tape serialized NO terminal with inversion witness on work tape.
Toy permutation evaluation is a finite table, not cryptographic hardness or asymptotic compiler.
"""
from pathlib import Path
from itertools import product
import importlib.util,sys,random
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
N=P.N

def word(x,n):return tuple((x>>i)&1 for i in range(n))
def form(f,y,n):
    # CNF excludes exactly the nonpreimages; toy truth table only.
    clauses=[tuple((j,1-b) for j,b in enumerate(word(x,n))) for x in range(1<<n) if f[x]!=y]
    clauses.extend(((j,0),(j,1)) for j in range(n))
    return P.encode(clauses)

def compile_table(f,y,n):
    # Target written literally to work tape 0. Comparison uses tape cells;
    # candidate evaluator table is independent of y, every candidate tried in order.
    keys=[('start',),('dead',)]+[('load',j) for j in range(n)]
    keys += [('rew',c) for c in range(1<<n)]
    keys += [('cmp',c,j) for c in range(1<<n) for j in range(n)]
    keys += [('emit',c,j) for c in range(1<<n) for j in range(n)]
    ids={s:i for i,s in enumerate(keys)};q=len(keys)
    def row(s,a,w):
        tag,*args=keys[s]
        def ret(dest,wr=None,mv=None):
            ws=list(w);ms=[1]*5
            if wr is not None:ws[wr[0]]=wr[1]
            if mv is not None:ms[mv[0]]=mv[1]
            return N.Row(q+1 if dest=='NO' else ids[dest],tuple(ws)+(1,)+tuple(ms))
        if tag=='start':return ret(('load',0),mv=(0,2))
        if tag=='dead':return ret(('dead',))
        if tag=='load':
            j=args[0];last=j+1==n
            return ret(('rew',0) if last else ('load',j+1),wr=(0,1+word(y,n)[j]),mv=(0,0 if last else 2))
        if tag=='rew':
            c=args[0];return ret(('cmp',c,0) if w[0]==0 else ('rew',c),mv=(0,2 if w[0]==0 else 0))
        if tag=='cmp':
            c,j=args
            if w[0] != 1+word(f[c],n)[j]:
                return ret(('dead',) if c+1==1<<n else ('rew',c+1),mv=(0,0))
            if j+1==n:return ret(('emit',c,0),mv=(1,2))
            return ret(('cmp',c,j+1),mv=(0,2))
        if tag=='emit':
            c,j=args
            return ret('NO' if j+1==n else ('emit',c,j+1),wr=(1,1+word(c,n)[j]),mv=(1,2))
        raise AssertionError
    rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
    E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
    return E,rows,q

def snap(M):return M.t,M.s,M.h,tuple(M.head),tuple(tuple(sorted(t.items())) for t in M.tapes)
def run(F,rows,q,limit):
    M=N.Machine(F[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    rec=[snap(M)]
    while M.s<q and M.t<limit:
        M.step();rec.append(snap(M))
    return rec

def lift_terminal(F,record,q,n):
    if record[-1][1]!=q+1:return None
    tape=dict(record[-1][4][1]);b=[]
    for j in range(n):
        trit=tape.get(j+1,0)
        if trit not in (1,2):return None
        b.append(trit-1)
    w=P.mark(tuple(b))
    return w if P.verify(F,w) else None

rng=random.Random(1890);runs=rows_checked=upgrades=missing=0
for n in (2,3):
    f=list(range(1<<n));rng.shuffle(f)
    # Include a non-surjective toy table; no terminal record for missing image.
    tables=(f, [x&~1 for x in f])
    for f in tables:
        for y in range(1<<n):
            F=form(f,y,n);E,rows,q=compile_table(f,y,n)
            rec=run(F,rows,q,300)
            assert rec==run(F,rows,q,300) # exact repeated real trace, including terminal work cells
            rows_checked+=len(rec)-1;runs+=1
            w=lift_terminal(F,rec,q,n)
            if y in f:
                assert rec[-1][1]==q+1 and rec[-1][0]< (len(F)+2)**2
                assert w is not None and P.verify(F,w) and not P.verify(F,())
                # Genuine NO with invalid first challenge passes; genuine NO with valid later challenge fails.
                assert (rec[-1][1]==q+1 and not P.verify(F,()))
                assert not (rec[-1][1]==q+1 and not P.verify(F,w))
                upgrades+=1
            else:
                assert rec[-1][1]<q and w is None
                missing+=1
print(f'actual serialized native runs={runs}; genuine local transition rows={rows_checked}; valid repeated-key NO upgrades={upgrades}; missing-image nonterminal controls={missing}')
