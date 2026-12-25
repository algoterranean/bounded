"""Finite L305 controls: fresh-name padding injection and batch pullback counts.
Does not simulate D94a or formalize native proof or T.
"""
from itertools import product
from random import Random
R=Random(305)
def raw(cs):
    return ''.join('000'+''.join(('010' if v else '011')+'100'*i+'101' for i,v in c)+'001' for c in cs)
def sat(cs,w):
    return all(any(bool(w[i-1])==v for i,v in c) for c in cs)
def maximum(cs):
    return max((i for c in cs for i,v in c),default=0)
padding_checks=map_checks=split_checks=0
for _ in range(120):
    B={}
    for _ in range(R.randrange(2,9)):
        f=[[(R.randrange(1,5),bool(R.randrange(2))) for __ in range(R.randrange(1,3))] for ___ in range(R.randrange(0,4))]
        B[raw(f)]=f
    L=2+sum(len(f)+1 for f in B)
    P={};last=L
    for word,f in B.items():
        i=maximum(f)+1
        clause=[(i,True),(i,False)]
        length=len(raw([clause]))
        t=max(L+1,(last-len(word))//length+1)
        p=f+[clause]*t
        v=raw(p)
        assert len(v)>last and v not in B
        assert len(v)<=(L+1)*66+L+(len(B)+1)*66
        for w in product((0,1),repeat=i-1):
            assert sat(f,w)==sat(p,w+(0,))==sat(p,w+(1,))
            padding_checks+=1
        P[word]=v;last=len(v)
    extra=[raw([[(1,True)]]*j) for j in range(1,12)]
    U=list(set(B)|set(P.values())|set(extra))
    for _ in range(80):
        k=R.randrange(1,len(U)//2+1)
        z=R.sample(U,2*k)
        out=[P.get(x,x) for x in z]
        assert all(x not in B for x in out)
        assert len(set(out))>=k
        assert all(out.count(y)<=2 for y in set(out))
        map_checks+=1
        x=list(dict.fromkeys(out))[:k]
        t=R.randrange(k)
        target=len(R.choice(out))
        on=sum(len(y)==target for y in x)
        assert on>=k-t or sum(len(y)!=target for y in x)>=t+1
        split_checks+=1
print('L305 padding assignment checks',padding_checks,'batch maps',map_checks,'width splits',split_checks)
