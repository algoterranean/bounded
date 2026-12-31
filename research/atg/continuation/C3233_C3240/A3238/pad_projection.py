"""Exact supplied CP deletion of I_p block and scalar padding.
Actual D3202 characteristic-two basis; no rank-decision oracle."""
from pathlib import Path
from itertools import product
from random import Random
import sys
D=Path(__file__).resolve().parents[2];sys.path.insert(0,str(D/'C3201_C3208/D3202'))
from parity3202 import mulfield
from functools import reduce
from operator import xor

def dot(a,b,mul):return reduce(xor,(mul(x,y)for x,y in zip(a,b)),0)
def cp(terms,shape,mul):
    return tuple(reduce(xor,(mul(mul(a[i],b[j]),c[k])for a,b,c in terms),0)for i,j,k in product(*(range(x)for x in shape)))
def gauss(A,mul,q,inv=False):
    M=[list(r)+([int(i==j)for j in range(len(A))] if inv else []) for i,r in enumerate(A)]
    p=0; piv=[]; ncol=len(A[0])
    for j in range(ncol):
        t=next((i for i in range(p,len(M))if M[i][j]),None)
        if t is None:continue
        M[p],M[t]=M[t],M[p]
        z=next(v for v in range(1,q)if mul(M[p][j],v)==1)
        M[p]=[mul(z,x)for x in M[p]]
        for i in range(len(M)):
            if i!=p:
                z=M[i][j];M[i]=[x^mul(z,y)for x,y in zip(M[i],M[p])]
        piv.append(j);p+=1
        if p==len(M):break
    return ([r[ncol:]for r in M] if inv else None),piv
def project(terms,old,p,q,mul,nfield):
    a,b,c=old; m=p+q
    # Choose pivot columns of first-factor matrix restricted to padding rows.
    A=[[x[0][a+j]for x in terms]for j in range(m)]
    _,piv=gauss(A,mul,nfield);assert len(piv)==m
    C=[[A[i][j]for j in piv]for i in range(m)]
    CI,ps=gauss(C,mul,nfield,True);assert len(ps)==m
    Z=[[terms[j][0][i]for j in piv]for i in range(a)]
    corr=[[dot(row,[CI[l][i]for l in range(m)],mul)for i in range(m)]for row in Z]
    out=[]; mixed=0
    for i,(x,y,z)in enumerate(terms):
        xx=tuple(x[j]^dot(corr[j],x[a:],mul)for j in range(a))
        if i in piv:
            assert not any(xx);mixed+=any(x[:a]);continue
        out.append((xx,y[:b],z[:c]))
    return out,mixed
def unit(n,i):return tuple(int(j==i)for j in range(n))
rng=Random(3238);counts=[0]*4
for f in (0b11,0b1011):
    nfield=1<<(f.bit_length()-1);mul=mulfield(f)
    for case in range(24):
        old=(2,3,2);p=2;q=1;new=(old[0]+p+q,old[1]+p+q,old[2]+1+q)
        T=[tuple(tuple(rng.randrange(nfield)for _ in range(d))for d in old)for j in range(3)]
        pad=[tuple(v+(0,)*(d-len(v))for v,d in zip(term,new))for term in T]
        for j in range(p+q):
            pad.append(tuple(unit(d,i)for d,i in zip(new,(old[0]+j,old[1]+j,old[2]+max(0,j-p+1)))))
        # Deliberately mixed cancel-pair at start, forces nontrivial pivot
        # and leaves two extra paid terms in original budget.
        mixed=[tuple(rng.randrange(nfield)for _ in range(d))for d in new]
        mixed[0]=mixed[0][:old[0]]+(1,)+mixed[0][old[0]+1:]
        terms=[tuple(mixed),tuple(mixed)]+pad
        dense=cp(terms,new,mul);td=cp(T,old,mul)
        expect=[]
        for i,j,h in product(*(range(x)for x in new)):
            if i<old[0] and j<old[1] and h<old[2]:v=td[(i*old[1]+j)*old[2]+h]
            else:
                l=i-old[0];v=int(0<=l<p+q and j==old[1]+l and h==old[2]+max(0,l-p+1))
            expect.append(v)
        assert dense==tuple(expect)
        out,m=project(terms,old,p,q,mul,nfield)
        assert len(out)==len(terms)-p-q and cp(out,old,mul)==td
        counts[0]+=1;counts[1]+=m;counts[2]+=len(terms);counts[3]+=len(out)
print("actual dense supplied CP padding projections, mixed old pivot terms, input terms, output terms",counts)
