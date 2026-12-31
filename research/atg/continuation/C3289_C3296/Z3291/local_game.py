"""Native local challenge roster and genuine elimination/backtrack.
Finite controls use deliberate omission of ambient-positive Val witnesses."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import N
def vals(n): return product((0,1),repeat=n)
def tag(i):
    return [[(0,True),(0,False)] if (i>>j)&1 else [(0,False),(0,True)]
            for j in range(10)]
# Interacting triple scopes, overlapping on up to two a variables.
ascope=[(0,1,2),(1,2,3),(2,3,4)]
bscope=[(0,1),(1,2),(2,3)]
S={};raws={};omitted=negative=0
desired=[(0,1,0),(1,0,1),(0,1,0)]
for i in range(3):
    for y in vals(1):
        for a in vals(3):
            for b in vals(2):
                k=(i,y,a,b); idx=len(raws)
                # Every factor allows its prescribed tuple for every b
                # except y=1 at first factor. Other tuples have a local
                # adversarial challenge, producing a varied DP.
                good=a==desired[i] and not (i==0 and y==(1,))
                allow=good or (sum(a)+sum(b)+i+y[0])%4!=0
                if i==0 and y==(1,): allow=False
                ambient=allow or (idx%3!=0)
                clauses=[[(0,True)]]+tag(idx)
                if not ambient: clauses.append([(0,False)])
                raw=N.encode_formula(clauses); raws[k]=raw
                assert any(N.raw_verify(raw,(w,)) for w in (0,1))==ambient
                S[k]=(1,) if allow else None
                omitted+=ambient and not allow
                negative+=not ambient
                if allow: assert N.raw_verify(raw,(1,))

def project(a,sc):return tuple(a[j] for j in sc)
def lookup(scope,table,a):return table[tuple(a[j] for j in scope)]
maxwidth=0; tests=positive=negative_choices=selectors=0
rows=[]
for y in vals(3):
    fs=[]
    for i,sc in enumerate(ascope):
        tab={a:all(S[i,(y[i],),a,b] is not None for b in vals(2)) for a in vals(3)}
        fs.append((sc,tab))
    # Actual variable elimination with separator tables and pointers.
    pointer=[]
    for v in range(5):
        hit=[f for f in fs if v in f[0]]
        fs=[f for f in fs if v not in f[0]]
        sep=tuple(sorted(set().union(*(set(sc) for sc,_ in hit))-{v}))
        maxwidth=max(maxwidth,len(sep))
        table={};witness={}
        for s in vals(len(sep)):
            a=dict(zip(sep,s))
            feasible=[]
            for bit in (0,1):
                a[v]=bit
                if all(lookup(sc,t,a) for sc,t in hit): feasible.append(bit)
            table[s]=bool(feasible)
            if feasible:witness[s]=feasible[0]
        pointer.append((v,sep,witness))
        fs.append((sep,table))
    ok=all(t[()] for _,t in fs)
    truth=False
    for a in vals(5):
        # Independent explicit global game brute force.
        semantic=all(all(S[i,(y[i],),project(a,ascope[i]),project(b,bscope[i])] is not None
                         for i in range(3)) for b in vals(4))
        local=all(all(S[i,(y[i],),project(a,ascope[i]),bb] is not None
                      for bb in vals(2)) for i in range(3))
        assert local==semantic;tests+=1
        truth|=semantic
        # Every rejected outer assignment has an explicit global
        # challenge, extending its false local slot by zeros.
        if not semantic:
            i,bb=next((i,bb) for i in range(3) for bb in vals(2)
                       if S[i,(y[i],),project(a,ascope[i]),bb] is None)
            b=[0]*4
            for j,z in zip(bscope[i],bb): b[j]=z
            assert S[i,(y[i],),project(a,ascope[i]),project(b,bscope[i])] is None
            negative_choices+=1
    assert truth==ok
    if ok:
        positive+=1;a={}
        for v,sep,w in reversed(pointer):
            a[v]=w[tuple(a[j] for j in sep)]
        aa=tuple(a[v] for v in range(5))
        for b in vals(4):
            for i in range(3):
                k=(i,(y[i],),project(aa,ascope[i]),project(b,bscope[i]))
                assert S[k] is not None and N.raw_verify(raws[k],S[k]);selectors+=1
        rows.append((y,aa))
print('literal local raw queries',len(raws),'ambient-positive omitted',omitted,'ambient-negative',negative)
print('global outer-choice comparisons',tests,'explicit negative challenges',negative_choices)
print('input words',8,'positive words',positive,'actual Val selector checks',selectors,'max separator width',maxwidth)
print('collected outer assignments',len(rows),'actual strategy table rows',selectors)
assert 0<positive<8
