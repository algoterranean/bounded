"""Compact first-context affine-source compiler + actual raw Horn lifting.
All prime arithmetic exact. The source fixture is a finite affine DAG,
not a discovered normalization of an arbitrary PV proof."""
from itertools import product,combinations
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify

def add(a,b,p): return tuple((x+y)%p for x,y in zip(a,b))
def scale(c,a,p):return tuple(c*x%p for x in a)
def affine_dag(p,m,ops,outs):
    # row contains constant followed by m unknown coefficients.
    rs=[(0,)+tuple(int(i==j) for j in range(m)) for i in range(m)]
    for op,*arg in ops:
        if op=='c':v=(arg[0]%p,)+(0,)*m
        elif op=='+':v=add(rs[arg[0]],rs[arg[1]],p)
        else:v=scale(arg[0],rs[arg[1]],p)
        rs.append(v)
    return tuple(rs[i][0] for i in outs),list(zip(*(rs[i][1:] for i in outs)))

def eval_dag(p,x,ops,outs):
    v=list(x)
    for op,*a in ops:
        v.append((a[0] if op=='c' else v[a[0]]+v[a[1]] if op=='+' else a[0]*v[a[1]])%p)
    return tuple(v[i] for i in outs)

def span_basis(cols,p):
    piv={}
    for col in cols:
        v=tuple(col)
        for j,u in sorted(piv.items()):
            v=add(v,scale(-v[j],u,p),p)
        if any(v):
            j=next(i for i,x in enumerate(v) if x)
            piv[j]=scale(pow(v[j],-1,p),v,p)
    return [u for _,u in sorted(piv.items())]

def image(p,offset,cols):
    basis=span_basis(cols,p)
    for a in product(range(p),repeat=len(basis)):
        x=offset
        for c,v in zip(a,basis):x=add(x,scale(c,v,p),p)
        yield x

def graph(F):
    return {e for cl in F for e in combinations(sorted({i for i,b in cl if b}),2)}
def cover(F):
    used=set()
    for u,v in sorted(graph(F)):
        if u not in used and v not in used:used.update((u,v))
    assert all(u in used or v in used for u,v in graph(F))
    return sorted(used)
def restrict(F,a):
    return [[(i,b) for i,b in c if i not in a]
            for c in F if not any(i in a and a[i]==b for i,b in c)]
def horn(F,N,a):
    pos={i for i,v in a.items() if v};changed=True
    while changed:
        changed=False
        for c in F:
            H={i for i,b in c if b}; assert len(H)<=1
            if {i for i,b in c if not b}<=pos:
                if not H:return None
                v=next(iter(H))
                if v not in pos:pos.add(v);changed=True
    return tuple(i in pos for i in range(N))

def solve(F,N,blocks):
    # blocks=(p,B,offset,columns), disjoint actual backdoor coordinate blocks.
    raw=encode_formula(F);checks=0;lifts=0
    S=[]
    for p,B,c,C in blocks:
        S.append((B, [v for v in image(p,c,C) if all(x<=1 for x in v)]))
    for z in product(*(v for _,v in S)):
        a={i:b for (B,_),v in zip(S,z) for i,b in zip(B,v)}
        w=horn(restrict(F,a),N,a);checks+=1
        if w is not None:
            assert raw_verify(raw,w);lifts+=1;return w,checks,lifts
    return None,checks,lifts
rng=Random(2825);coeffchecks=spans=branches=lifts=0
for _ in range(100):
    N=rng.randrange(2,8);m=rng.randrange(1,5)
    F=[[(i,True) for i in range(N)]]+[
      [(rng.randrange(N),bool(rng.randrange(2))) for _ in range(rng.randrange(0,5))]
      for _ in range(rng.randrange(1,9))]
    B=cover(F);cuts=[B[:len(B)//2],B[len(B)//2:]]
    blocks=[];ranges=[]
    for p,Bj in zip((2,3),cuts):
        ops=[]
        for i in range(7):
            j=m+i;k=rng.randrange(3)
            if k==0:ops.append(('c',rng.randrange(p)))
            elif k==1:ops.append(('+',rng.randrange(j),rng.randrange(j)))
            else:ops.append(('*',rng.randrange(p),rng.randrange(j)))
        if not Bj:
            # empty output image has exactly one element
            c=();cols=[];outs=[]
        else:
            outs=[rng.randrange(m+7) for _ in Bj]
            c,cols=affine_dag(p,m,ops,outs)
        truth=set()
        for x in product(range(p),repeat=m):
            y=eval_dag(p,x,ops,outs)
            if Bj:
                t=c
                for a,v in zip(x,cols):t=add(t,scale(a,v,p),p)
                assert t==y
            truth.add(y);coeffchecks+=1
        actual=set(image(p,c,cols));assert actual==truth;spans+=1
        ranges.append({v for v in truth if all(x<=1 for x in v)})
        blocks.append((p,Bj,c,cols))
    raw=encode_formula(F)
    want=any(raw_verify(raw,w) and
      all(tuple(w[i] for i in Bj) in R for Bj,R in zip(cuts,ranges))
      for w in product((0,1),repeat=N))
    got,c,l=solve(F,N,blocks);assert (got is not None)==want
    branches+=c;lifts+=l
# Actual clique positive-pair graph, minimum VC=N-1, large backdoor.
# Rank one on each block; affine ranges contain all-ones supported witness.
N=30; F=[[(i,True) for i in range(N)]] + [[(0,False),(j,True)] for j in range(1,N)]
B=cover(F);assert len(B)==N
blocks=[(p,C,(0,)*len(C),[(1,)*len(C)]) for p,C in zip((2,3),(B[:15],B[15:]))]
w,c,l=solve(F,N,blocks);assert w is not None and raw_verify(encode_formula(F),w)
print('actual affine DAG coefficients',coeffchecks,'exact field spans',spans,'Horn branch checks',branches,'literal witness lifts',lifts)
print('large minVC',N-1,'cover',len(B),'mixed rank sum',2,'actual tested branches',c)
