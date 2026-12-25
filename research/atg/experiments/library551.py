from itertools import combinations
from math import comb
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf

def omit(h,d,b):
    lam=d*(b-1)//b
    classes=[[] for _ in range(h)]
    for I in combinations(range(h),d):classes[sum(I)%h].append(I)
    chosen=sorted(range(h),key=lambda j:(-len(classes[j]),j))[:lam]
    H={I for j in chosen for I in classes[j]}
    assert h*len(H)>=lam*comb(h,d)
    assert d*len(H)<=lam*comb(h,d-1)
    faces={}
    for I in H:
        for S in combinations(I,d-1):faces[S]=faces.get(S,0)+1
    assert max(faces.values(),default=0)<=lam
    return lam,H

def find(W,H,d):
    if not W:return True
    a=W[0]; T=W[1:]
    for B in combinations(T,d-1):
        I=(a,)+B
        if I not in H and find(tuple(x for x in T if x not in B),H,d):return True
    return False
def raw(m,h,d,H):
    tags=[m+i+1 for i in range(h)]
    lower=[I for t in range(2,d) for I in combinations(range(h),t)]
    top=[I for I in combinations(range(h),d) if I not in H]
    clauses=[[a] for a in tags]
    for j,I in enumerate(lower+top,1):
        z=m+h+j
        clauses += [[-z,tags[i]] for i in I]+[[z]+[-tags[i] for i in I]]
    return len(cnf(clauses))

def main():
    Wtests=closures=costs=0;rng=Random(551)
    for h,d,b in ((6,3,2),(7,3,2),(8,3,2),(9,3,3),(10,3,3),(12,3,3),(12,4,2),(16,4,3),(18,3,4),(20,5,2),(25,4,3)):
        lam,H=omit(h,d,b); N=b*d
        assert lam*b<d*(b-1)+1
        if comb(h,N)<=1000: Ws=list(combinations(range(h),N))
        else:Ws=[tuple(sorted(rng.sample(range(h),N))) for _ in range(150)]
        for W in Ws:
            missing=sum(I in H for I in combinations(W,d))
            assert d*missing<=lam*comb(N,d-1)
            assert b*missing<comb(N,d)
            assert find(W,H,d);Wtests+=1
        if h<=10:
            L={sum(1<<i for i in I) for t in range(1,d+1) for I in combinations(range(h),t) if I not in H}
            U={0}
            for _ in range(b):U|={u|v for u in U for v in L}
            assert U=={u for u in range(1<<h) if u.bit_count()<=N};closures+=1
        if h<=12:
            A=sum(comb(h,t) for t in range(2,d));C=comb(h,d);Q=len(H)
            for m in (0,1,7):
                delta=(24*d+12)*Q+3*(d+1)*sum(m+h+A+j for j in range(C-Q+1,C+1))+6*sum(m+i+1 for I in H for i in I)
                assert raw(m,h,d,set())-raw(m,h,d,H)==delta;costs+=1
    print(f'packing layouts=11; top matching tests={Wtests}; exact small union closure={closures}; native serialized width savings={costs}')
if __name__=='__main__':main()
