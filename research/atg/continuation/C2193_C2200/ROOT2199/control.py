"""Exact fixed-prime extension-ring interpolation, no rational arithmetic.

Checks actual Q.val witness-weight polynomials and tensor powers from C2012.
The implementation is not an archived native PV proof or efficient SAT solver.
"""
from itertools import product
from pathlib import Path
import sys, random

def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a

def rem(a,b,p):
    a=trim([x%p for x in a])
    assert b[-1]==1
    while len(a)>=len(b):
        c=a[-1]; k=len(a)-len(b)
        for i,bi in enumerate(b): a[i+k]=(a[i+k]-c*bi)%p
        a=trim(a)
    return a

def irred(p,m):
    for tail in product(range(p),repeat=m):
        f=tail+(1,)
        if all(rem(f,d+(1,),p) for k in range(1,m//2+1) for d in product(range(p),repeat=k)):
            return f
    raise AssertionError("no irreducible polynomial")

class Ring:
    def __init__(self,p,s,d):
        self.p=p; self.s=s; self.M=p**s; self.m=1
        while p**self.m<d+1: self.m+=1
        self.f=irred(p,self.m)
        self.z=self.c(0); self.o=self.c(1)
    def c(self,x): return (x%self.M,)+(0,)*(self.m-1)
    def add(self,a,b):return tuple((x+y)%self.M for x,y in zip(a,b))
    def neg(self,a):return tuple(-x%self.M for x in a)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        t=[0]*(2*self.m-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):t[i+j]=(t[i+j]+x*y)%self.M
        for k in range(2*self.m-2,self.m-1,-1):
            u=t[k]
            for i in range(self.m):t[k-self.m+i]=(t[k-self.m+i]-u*self.f[i])%self.M
        return tuple(t[:self.m])
    def inv(self,a):
        u=next(b for b in product(range(self.p),repeat=self.m)
               if tuple(x%self.p for x in self.mul(a,b))==self.o)
        r=self.sub(self.o,self.mul(a,u)); z=self.z; t=self.o
        for _ in range(self.s): z=self.add(z,t);t=self.mul(t,r)
        assert t==self.z
        z=self.mul(u,z)
        assert self.mul(a,z)==self.o
        return z
    def evaluate(self,a,x):
        z=self.z
        for c in reversed(a): z=self.add(c,self.mul(x,z))
        return z
    def pmul(self,a,b):
        c=[self.z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=self.add(c[i+j],self.mul(x,y))
        return c
    def nodes(self,d):return list(product(range(self.p),repeat=self.m))[:d+1]
    def recover(self,xs,ys):
        k=len(xs); out=[self.z]*k
        for j,x in enumerate(xs):
            den=self.o;pol=[self.o]
            for i,y in enumerate(xs):
                if i!=j:pol=self.pmul(pol,[self.neg(y),self.o]);den=self.mul(den,self.sub(x,y))
            c=self.mul(ys[j],self.inv(den))
            out=[self.add(t,self.mul(c,u)) for t,u in zip(out,pol)]
        return out

rng=random.Random(2199)
checks=0
for p in (2,3,5,7):
    for s in (1,2,4,7):
        for d in (p,2*p+1,17):
            R=Ring(p,s,d);xs=R.nodes(d)
            for _ in range(3):
                a=[tuple(rng.randrange(R.M) for _ in range(R.m)) for _ in xs]
                ys=[R.evaluate(a,x) for x in xs]
                assert R.recover(xs,ys)==a
                checks+=1
            # Base-ring alias at full precision, recovered by residue extension.
            a=[R.z]*(d+1)
            a[1]=R.c(-p**(s-1));a[p]=R.c(p**(s-1))
            assert any(v!=R.z for v in a)
            assert all(R.evaluate(a,R.c(k))==R.z for k in range(p+2))
            assert R.recover(xs,[R.evaluate(a,x) for x in xs])==a
            checks+=1
print("random extension interpolation and base-ring alias controls",checks)

cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
cases=[
    (2,(((0,1),(1,1)),)),
    (3,(((0,1),(1,0)),((1,1),(2,1)))),
    (3,(((0,1),),((0,0),),((1,1),(2,0)))),
    (3,(((0,1),),((1,1),),((2,0),))),
    (4,(((0,1),(1,0)),((1,1),(2,0)),((2,1),(3,0)),((3,1),(0,0)))),
]
def iconv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
nchecks=0
for width,clauses in cases:
    F=bytes(Q.mark(Q.N.encode_formula(clauses))); counts=[0]*(width+1)
    for w in product((0,1),repeat=width):
        if Q.val(F,bytes(Q.mark(w))):counts[sum(w)]+=1
    for N in (2,3,5):
        pp=[1]
        for _ in range(N):pp=iconv(pp,counts)
        d=N*width
        for p in (2,3):
            for s in (2,5):
                R=Ring(p,s,d);xs=R.nodes(d)
                a=[R.c(c) for c in counts]
                ys=[]
                for x in xs:
                    y=R.evaluate(a,x); z=R.o
                    for _ in range(N):z=R.mul(z,y)
                    ys.append(z)
                recovered=R.recover(xs,ys)
                assert recovered==[R.c(c) for c in pp]
                nchecks+=1
print("actual marked Q.val tensor witness-polynomial powers",nchecks)

# Exact base-ring decomposition of a grouped three-party restriction.
# Tensor input is actual marked CNF/witness incidence Q.val; grouping the
# copies first means m^(k-1), NOT m^(k*N-1).
fset=[bytes(Q.mark(Q.N.encode_formula(c))) for c in (
    (((0,1),(1,1)),), (((0,1),),((1,0),)), (((0,0),(1,0)),))]
def inc(f,w0,w1): return int(Q.val(fset[f],bytes(Q.mark((w0,w1)))))
cases=0
for p in (2,3,5):
    R=Ring(p,3,7);esh=[tuple(int(j==i) for j in range(R.m)) for i in range(R.m)]
    for N in (1,2,3):
        alphabets=[list(product(range(d),repeat=N)) for d in (3,2,2)]
        T={ix: 1 for ix in product(*alphabets) if all(inc(a,b,c) for a,b,c in zip(*ix))}
        A=[{x:tuple(rng.randrange(R.M) for _ in range(R.m)) for x in aa} for aa in alphabets]
        full=R.z
        for a,b,c in T:
            full=R.add(full,R.mul(R.mul(A[0][a],A[1][b]),A[2][c]))
        # Expand only first two maps in basis.  Absorb basis products and final
        # base-linear projection into third map, so each summand uses base maps.
        value=0
        for i,j in product(range(R.m),repeat=2):
            e=R.mul(esh[i],esh[j])
            L={c:R.mul(e,A[2][c])[0] for c in alphabets[2]}
            val=sum(A[0][a][i]*A[1][b][j]*L[c] for a,b,c in T)%R.M
            value=(value+val)%R.M
        assert full[0]==value
        cases+=1
print("actual grouped 3-party Q.val tensor base restriction conversion",cases)
