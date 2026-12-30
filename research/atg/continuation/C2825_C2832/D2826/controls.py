from itertools import product,combinations
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify

def affine_solve(F):
    groups={}
    for c in F:
        scope=tuple(sorted({i for i,s in c}))
        groups.setdefault(scope,[]).append(c)
    rows=[]
    for sc,cs in groups.items():
        if len(sc)>4:return 'unknown'
        R=[a for a in product((0,1),repeat=len(sc))
           if all(any(a[sc.index(i)]==s for i,s in c) for c in cs)]
        if not R:return None
        eq=[]
        for mask in range(1,1<<len(sc)):
            vals={sum(a[j] for j in range(len(sc)) if mask>>j&1)%2 for a in R}
            if len(vals)==1:eq.append((mask,next(iter(vals))))
        G=[a for a in product((0,1),repeat=len(sc))
           if all(sum(a[j] for j in range(len(sc)) if mask>>j&1)%2==b for mask,b in eq)]
        if set(G)!=set(R):return 'unknown'
        rows.extend((sum(1<<sc[j] for j in range(len(sc)) if mask>>j&1),b) for mask,b in eq)
    piv={}
    for row,b in rows:
        while row:
            i=row.bit_length()-1
            if i not in piv:
                piv[i]=(row,b);break
            old,c=piv[i];row^=old;b^=c
        if not row and b:return None
    val=0
    for i,(row,b) in sorted(piv.items()):
        if (row&val).bit_count()%2!=b:val|=1<<i
    return {i:(val>>i)&1 for sc in groups for i in sc}

def parity_clause(a,b,v):
    return [[(a,not bool(x)),(b,not bool(y))] for x,y in product((0,1),repeat=2) if x^y!=v]

def horn_solve(F):
    pos=set()
    for _ in range(1+sum(len(c) for c in F)):
        before=len(pos)
        for c in F:
            head={i for i,s in c if s};body={i for i,s in c if not s}
            if len(head)>1:return 'unknown'
            if body<=pos:
                if not head:return None
                pos.update(head)
        if len(pos)==before:return {i:int(i in pos) for c in F for i,s in c}
    raise AssertionError("no halt")

rng=Random(2826); local=glue=0
for trial in range(48):
    # three cliques in a path: [0..3], [3..6], [6..9].
    blocks=[];truth=[rng.randrange(2) for _ in range(10)]
    for j in range(3):
        V=range(3*j,3*j+4)
        if j!=1:
            F=[c for x,y in combinations(V,2) for c in parity_clause(x,y,truth[x]^truth[y])]
        else:
            F=[[(x,False),(y,True)] for x,y in combinations(V,2)]
        blocks.append(F)
    # exact two allowed bit values flow toward root at each articulation
    allowed={0,1}; records={}
    for j in reversed(range(3)):
        cur=set()
        for x in (0,1):
            for y in allowed:
                F=blocks[j]+[[(3*j,bool(x))],[(3*j+3,bool(y))]]
                a=affine_solve(F)
                if a=='unknown':a=horn_solve(F)
                assert a!='unknown'
                if a is not None:
                    assert all(any(a[i]==s for i,s in c) for c in F)
                    cur.add(x);records[j,x]=(y,a);local+=1
        allowed=cur
    assert allowed
    a={};x=min(allowed)
    for j in range(3):
        y,part=records[j,x]
        assert all(a[i]==v for i,v in part.items() if i in a)
        a.update(part);x=y
    assert raw_verify(encode_formula(sum(blocks,[])),tuple(a[i] for i in range(10)))
    glue+=1
print(f'PASS {local} actual affine/Horn conditioned block witnesses, {glue} merged raw SAT witnesses')
