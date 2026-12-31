"""Restricted succinct CP validity reduction on genuine ROOT3255 powers."""
from pathlib import Path
import sys
from itertools import product
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3265_C3272/D3266'))
from canon import Plan,reference_base,U,A,ST,P,N,W
KNOWN=tuple(N.encode_formula([]))

def width(raw):
    n,F=ST.parse_raw(raw)
    return n
def chi(raw,m,i):
    return int(N.raw_verify(raw,tuple((i>>b)&1 for b in range(m))))
class Mutated:
    """Actual canonical source CP with ONE existing first-mode factor toggled
    on coordinates whose low m bits satisfy native raw CNF F.
    The term count, original target and all other factors stay fixed."""
    def __init__(self,raw,j=None):
        self.raw=tuple(raw);self.m=width(self.raw)
        self.p=Plan(KNOWN,max(1,self.m)if j is None else j)
        assert self.p.N>=2**self.m
        self.sig=self.p.eval(())
    def bit(self,pos):
        b=self.p.bit(pos,self.sig)
        # first term index 0, first axis -> positions smaller than powered side N
        if pos<self.p.N:
            b^=chi(self.raw,self.m,pos)
        return b
    def changed(self,i):
        assert 0<=i<self.p.N
        return self.bit(i)^self.p.bit(i,self.sig)
    def witness_difference(self,v):
        # v actual satisfying assignment of raw (little-endian address).
        assert N.raw_verify(self.raw,v)
        i=sum(int(b)<<j for j,b in enumerate(v))
        # Choose a nonzero coordinate of fixed term0's base second factor
        # and its derivative unit e_0 in base third factor. Repeat j times.
        p=self.p
        y=min(p.mats[0][1])
        Y=A.flat((y,)*p.j,p.n);Z=0
        assert self.p.bit(self.p.N+Y,self.sig)==1
        assert self.p.bit(2*self.p.N+Z,self.sig)==1
        assert self.changed(i)==1
        return i,Y,Z

def dense_reference():
    p=Plan(KNOWN,1);sig=p.eval(())
    R=ST.compile_system(p.D.eqs);w=P.unpack(R.witness(sig,U.mul2),R.dim)
    shp,core,ax=P.eq_core(p.a0,p.c0)
    T0=P.pad(R.T,R.dim,w,shp,core,ax)
    shp,core,ax=P.diag_core(p.s)
    T1=P.pad(T0.T,T0.d,T0.terms,shp,core,ax)
    assert T1.d==(p.n,)*3 and len(T1.terms)==p.k
    assert P.check(T1.T,T1.d,T1.terms,U.mul2)
    return p,T1

def actual_dense_mutation(M,p,T):
    assert M.p.j==1 and p.n==M.p.n and p.k==M.p.k
    ts=list(T.terms);x,y,z=ts[0]
    xx=tuple(M.bit(i)for i in range(p.n))
    assert tuple(a^b for a,b in zip(xx,x))==tuple(M.changed(i)for i in range(p.n))
    ts[0]=(xx,y,z)
    return ts
