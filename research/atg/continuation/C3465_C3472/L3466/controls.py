"""Exact finite arithmetic controls: cursor walk over original six-token grammar."""
from itertools import product
from math import factorial

def beta_pack(xs):
    b=(max(xs,default=0)+1)*factorial(max(1,len(xs)));a=0;m=1
    for j,x in enumerate(xs):
        d=1+(j+1)*b
        a+=m*(((x-a)*pow(m,-1,d))%d);m*=d
    return a,b
def beta(z,i):return z[0]%(1+(i+1)*z[1])
def raw(clause):
    return [0]+[z for v,p in clause for z in [2 if p else 3]+[4]*(v+1)+[5]]+[1]
def literals(q):
    return [(i,a,int(q[i]==2)) for i in range(len(q)) for a in range(len(q))
            if i+a+2<len(q) and q[i] in (2,3) and
            q[i+1:i+a+2]==[4]*(a+1) and q[i+a+2]==5]
def walk(q):
    assert q[0]==0 and q[-1]==1
    l=literals(q);d=0;off=[0];va=[];po=[]
    for _ in range(len(q)+1):
        assert len(va)<=d
        if q[d+1]==1:
            assert d+1==len(q)-1
            break
        candidates=[(a,p)for i,a,p in l if i==d+1]
        assert len(candidates)==1
        a,p=candidates[0];d+=a+3;off.append(d);va.append(a);po.append(p)
    else:raise AssertionError("unclosed")
    assert [(d+1,a,p) for d,a,p in zip(off,va,po)]==l
    return tuple(map(beta_pack,(off,va,po))),len(va),l
clauses=hits=prefixes=assignments=0
for k in range(5):
    for c in product(product(range(3),range(2)),repeat=k):
        q=raw(c);(off,va,po),n,l=walk(q)
        assert n==k and beta(off,0)==0 and beta(off,n)+1==len(q)-1
        for i in range(n):
            assert beta(off,i+1)==beta(off,i)+beta(va,i)+3
        for w in product(range(2),repeat=3):
            assignments+=1
            for i in range(n+1):
                h=any(w[a]==p for j,a,p in l if j<beta(off,i)+1)
                v=any(w[beta(va,j)]==beta(po,j) for j in range(i))
                assert h==v;prefixes+=1
            assert any(w[a]==p for _,a,p in l)==any(w[beta(va,j)]==beta(po,j) for j in range(n));hits+=1
        clauses+=1
print("original token grammar finite cursor controls",clauses,"clauses",assignments,"assignments",prefixes,"prefixes",hits,"full hits")
