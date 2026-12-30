"""Finite signed-incidence effect and exact menu checks; no native proof/independence."""
from itertools import product
from random import Random
rng=Random(1323)

def prime_gt(w):
    p=max(2,w+1)
    while any(p%i==0 for i in range(2,int(p**0.5)+1)):p+=1
    return p

def val(f,a):return all(any(a[j]==s for j,s in c) for c in f)
def counts(f,a):return tuple(sum(a[j]==s for j,s in c) for c in f)
def signed(f,v,p):
    off=tuple(sum(not s for j,s in c)%p for c in f)
    M=[[sum((1 if s else -1) for j,s in c if j==k)%p for k in range(v)] for c in f]
    return off,M

def matvec(M,a,p):return tuple(sum(c*x for c,x in zip(row,a))%p for row in M)
def add(a,b,p):return tuple((x+y)%p for x,y in zip(a,b))
def sub(a,b,p):return tuple((x-y)%p for x,y in zip(a,b))
def axpy(a,b,c,p):return tuple((x+c*y)%p for x,y in zip(a,b))

class Basis:
    def __init__(self,p,n):self.p=p;self.n=n;self.rows=[];self.piv=[]
    def reduce(self,v):
        coeff=[]
        for j,b in zip(self.piv,self.rows):
            t=v[j]; coeff.append(t);v=axpy(v,b,-t,self.p)
        return v,tuple(coeff)
    def insert(self,v):
        res,_=self.reduce(v)
        if any(res):
            j=next(i for i,x in enumerate(res) if x)
            self.piv.append(j);self.rows.append(tuple(x*pow(res[j],-1,self.p)%self.p for x in res))
    def coord(self,v):
        res,c=self.reduce(v);assert not any(res);return c
    def lift(self,c):
        v=(0,)*self.n
        for t,b in zip(c,self.rows):v=axpy(v,b,t,self.p)
        return v

def solve(f,blocks,v):
    p=prime_gt(max((len(c) for c in f),default=0));off,M=signed(f,v,p)
    base=[0]*v
    for indices,menu in blocks:
        for j,x in zip(indices,menu[0]):base[j]=x
    basecount=add(off,matvec(M,base,p),p)
    deltas=[];basis=Basis(p,len(f))
    for ind,menu in blocks:
        row=[]
        for choice in menu:
            vec=[0]*v
            for j,x in zip(ind,choice):vec[j]=x-base[j]
            d=matvec(M,vec,p);row.append(d);basis.insert(d)
        deltas.append(row)
    opts=[[basis.coord(d) for d in row] for row in deltas]
    reach={(0,)*len(basis.rows):()}
    for row in opts:
        nxt={}
        for s,path in reach.items():
            for i,a in enumerate(row):nxt.setdefault(add(s,a,p),path+(i,))
        reach=nxt
    found=None
    for coord,path in reach.items():
        full=add(basecount,basis.lift(coord),p)
        if all(full):
            x=[0]*v
            for (indices,menu),i in zip(blocks,path):
                for j,y in zip(indices,menu[i]):x[j]=y
            assert val(f,x) and tuple(counts(f,x))==full
            found=x;break
    return found,len(reach),len(basis.rows),p,basecount,{basis.lift(x) for x in reach}

count_checks=0;reach_checks=0;cases=0;rank_checks=0
for _ in range(450):
    v=rng.randrange(8);f=[[(rng.randrange(v),bool(rng.randrange(2))) for __ in range(rng.randrange(8))] if v else [] for _ in range(rng.randrange(9))]
    p=prime_gt(max((len(c) for c in f),default=0));off,M=signed(f,v,p)
    for x in product((0,1),repeat=v):
        assert add(off,matvec(M,x,p),p)==counts(f,x)
        assert all(counts(f,x))==val(f,x);count_checks+=1
    ids=list(range(v));rng.shuffle(ids);blocks=[]
    while ids:
        k=rng.randint(1,min(len(ids),3));part=ids[:k];ids=ids[k:]
        opts=list(product((0,1),repeat=k));menu=rng.sample(opts,rng.randint(1,len(opts)));blocks.append((part,menu))
    found,states,r,p,basecount,delta=solve(f,blocks,v)
    brute_valid=False;image=set()
    for choice in product(*(menu for _,menu in blocks)):
        x=[0]*v
        for (idx,_),a in zip(blocks,choice):
            for j,z in zip(idx,a):x[j]=z
        brute_valid|=val(f,x);image.add(sub(counts(f,x),basecount,p));reach_checks+=1
    assert (found is not None)==brute_valid and image==delta and states==len(image)
    assert states<=p**r;rank_checks+=1;cases+=1
print(f'formula cases={cases}; exact signed true-count checks={count_checks}; brute block-image checks={reach_checks}; projection-state rank checks={rank_checks}')
