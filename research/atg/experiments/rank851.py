#!/usr/bin/env python3
"""Finite exact F2 tensor-train factorization / actual native witness check."""
from pathlib import Path
from itertools import product
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V

def span_basis(rows):
    piv={}
    for row in rows:
        x=row
        while x:
            j=x.bit_length()-1
            if j in piv:x^=piv[j]
            else:piv[j]=x;break
    return list(piv.values())
def coords(B):
    dic={0:0}
    for j,b in enumerate(B):
        dic.update({x^b:c|(1<<j) for x,c in list(dic.items())})
    assert len(dic)==2**len(B)
    return dic
def pack(bs):return sum(int(b)<<i for i,b in enumerate(bs))
def factor(values,ell):
    bases=[]
    for j in range(ell+1):
        w=2**(ell-j)
        bases.append(span_basis([pack(values[i:i+w]) for i in range(0,len(values),w)]))
    R=max(map(len,bases));R=max(R,1)
    coeff=coords(bases[0])[pack(values)]
    maps=[]
    for j in range(ell):
        w=2**(ell-j-1);mask=(1<<w)-1;C=coords(bases[j+1]);prev=bases[j]
        un=[C[x&mask] for x in prev]+[0]*(R-len(prev))
        dn=[C[x>>w] for x in prev]+[0]*(R-len(prev))
        maps.append((un,dn))
    # Scalar residual basis in the final space is either [1] or [].
    final=1 if bases[-1] else 0
    return R,coeff,maps,final,[len(b) for b in bases]
def contract(model,address):
    R,x,maps,final,_=model
    for b,(M0,M1) in zip(address,maps):
        y=0;M=(M0,M1)[b]
        for j in range(R):
            if x>>j&1:y^=M[j]
        x=y
    return (x&final).bit_count()%2
rng=random.Random(851);n=entries=0
for ell in range(1,7):
    addrs=list(product((0,1),repeat=ell))
    for _ in range(25):
        vals=[rng.randrange(2) for _ in addrs]
        perm=rng.sample(range(ell),ell)
        ordered={tuple(x[p] for p in perm):v for x,v in zip(addrs,vals)}
        model=factor([ordered[x] for x in addrs],ell)
        assert model[0]==max(1,max(model[-1]))
        for x,v in zip(addrs,vals):assert contract(model,tuple(x[p] for p in perm))==v
        r=rng.randrange(1,len(vals)+1)
        names=list(range(1,2*r,2));F=cnf([[j if vals[i] else -j] for i,j in enumerate(names)])
        dense=['0']*names[-1]
        for i,j in enumerate(names):dense[j-1]=str(contract(model,tuple(addrs[i][p] for p in perm)))
        assert V(F,''.join(dense))
        n+=1;entries+=len(vals)
print('E851',n,'F2 TT decompositions,',entries,'exact index contractions and',n,'native sparse-name V checks PASS')
