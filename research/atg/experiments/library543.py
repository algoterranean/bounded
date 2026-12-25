from itertools import combinations
from random import Random
from functools import lru_cache
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf

def edges(h):return list(combinations(range(h),2))
def perfect(W,G):
    if not W:return True
    a,*rest=W
    return any((min(a,b),max(a,b)) in G and perfect([v for v in rest if v!=b],G) for b in rest)
def suff(h,b,H):
    adj=[set() for _ in range(h)]
    for i,j in H:adj[i].add(j);adj[j].add(i)
    if max(map(len,adj))>2*b-2:return False
    if any(adj[i]&adj[j] for i,j in H):return False
    if any(len(adj[i]&adj[j]&adj[k])>=3 for i,j,k in combinations(range(h),3)):return False
    return True
def width(m,h,G,order=None):
    J=len(G)
    if order is None:order=list(range(h+J))
    names=[m+1+order.index(j) for j in range(h+J)]
    clauses=[[names[i]] for i in range(h)]
    for v,(i,j) in enumerate(sorted(G)):
        z=names[h+v]; x=names[i]; y=names[j]
        clauses += [[-z,x],[-z,y],[z,-x,-y]]
    formula=sum(3*names[i]+12 for i in range(h))
    formula+=sum(9*names[h+v]+6*(names[i]+names[j])+60 for v,(i,j) in enumerate(sorted(G)))
    assert formula==len(cnf(clauses))
    return formula
def minimum(m,h,b):
    J=comb(h,2)-h*(b-1); c=3+6*(h-2*b+1)
    return c*(h*m+h*(h+1)//2)+9*(J*(m+h)+J*(J+1)//2)+12*h+60*J
def main():
    tests=suff_ok=feasible=costs=0; rng=Random(543)
    for h,b in ((4,2),(5,2),(6,2),(6,3)):
        E=edges(h); allE=set(E)
        for mask in range(1<<len(E)):
            H={e for i,e in enumerate(E) if mask>>i&1}; G=allE-H
            top=all(perfect(list(W),G) for W in combinations(range(h),2*b))
            ok=suff(h,b,H)
            assert not ok or top
            if top:
                assert len(G)>=comb(h,2)-h*(b-1); feasible+=1
                assert max(sum(i in e for e in H) for i in range(h))<=2*b-2
                if rng.randrange(30)==0: # genuine serialized cost, arbitrary name orders
                    order=list(range(h+len(G)));rng.shuffle(order)
                    assert width(2,h,G,order)>=minimum(2,h,b); costs+=1
                if all(sum(i in e for e in H)==2*b-2 for i in range(h)):
                    assert width(2,h,G)==minimum(2,h,b);costs+=1
            tests+=1;suff_ok+=ok
    samples=0
    for b in (2,3,4):
        D=2*b-2; M=2**D+1; h=2*M
        shifts=[2**i for i in range(D)]
        H={(i,M+(i+s)%M) for i in range(M) for s in shifts}
        assert len(H)==h*(b-1)
        assert len({(u-v)%M for u in shifts for v in shifts if u!=v})==D*(D-1)
        G=set(edges(h))-H
        for _ in range(300):
            W=rng.sample(range(h),2*b);assert perfect(W,G);samples+=1
        if h<=40: assert width(2,h,G)==minimum(2,h,b);costs+=1
    print(f'graphs={tests} sufficient={suff_ok} feasible={feasible}; cyclic sampled matchings={samples}; exact serialized cost checks={costs}')
if __name__=='__main__':main()
