"""Literal historical native CNF verification of LPN and small SIS collision fibers."""
from pathlib import Path
from itertools import product
from math import comb
from collections import Counter
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
rng=random.Random(3421)
def bvec(n,x):return tuple((x>>i)&1 for i in range(n))
class CNF:
    def __init__(self,bits):
        self.v=list(bits);self.C=[]
        self.zero=self.const(0);self.one=self.const(1)
    def const(self,x):
        z=len(self.v);self.v.append(x);self.C.append([(z,x)]);return z
    def gate(self,u,v,op):
        z=len(self.v)
        for a,b in product(range(2),repeat=2):
            self.C.append([(u,1-a),(v,1-b),(z,op(a,b))])
        self.v.append(op(self.v[u],self.v[v]));return z
    def xor(self,u,v):return self.gate(u,v,lambda a,b:a^b)
    def AND(self,u,v):return self.gate(u,v,lambda a,b:a&b)
    def OR(self,u,v):return self.gate(u,v,lambda a,b:a|b)
    def parity(self,ids):
        s=self.zero
        for i in ids:s=self.xor(s,i)
        return s
    def require(self,u,v):self.C.append([(u,v)])
    def count_ge(self,ids,j):
        v=[self.one]+[self.zero]*j
        for x in ids:
            v=[self.one]+[self.OR(v[t],self.AND(v[t-1],x)) for t in range(1,j+1)]
        return v[j]
    def add(self,a,b):
        c=self.zero;out=[]
        for x,y in zip(a,b):
            z=self.xor(x,y);out.append(self.xor(z,c));c=self.OR(self.AND(x,y),self.AND(z,c))
        return out
    def mulsum(self,row,inds,k):
        v=[self.zero]*k
        for a,i in zip(row,inds):
            v=self.add(v,[i if bit else self.zero for bit in bvec(k,a)])
        return v
    def check(self,expected):
        # Retain original variable universe incl unused bits.
        C=self.C+[[(u,0),(u,1)] for u in range(len(self.v))]
        raw=N.encode_formula(C)
        got=N.raw_verify(raw,tuple(self.v))
        assert got==expected,(got,expected)
        return len(raw)
counts=0
for n in range(1,65):
    m=16*n;t=4*n
    V=sum(comb(m,i) for i in range(t+1))
    assert 2**n*V*4**n<=2**m
    # Positive tail with Ber(1/8) exactly, using denominator 8^m.
    tail=sum(comb(m,i)*7**(m-i) for i in range(t+1,m+1))
    assert tail*2**n<=8**m
    assert (2**n*16**(4*n))*4**n<=27**(4*n)
    assert 2**n*5**(4*n)<=6**(4*n)
    counts+=1
print('exact LPN tail and volume scales',counts)
# Native raw controls; m=16n exactly, expected witness bit sum.
checks=bits=positive=0
for n in [1,2]:
    m=16*n
    for case in range(3):
        A=[tuple(rng.randrange(2) for _ in range(n)) for _ in range(m)]
        s=bvec(n,rng.randrange(1<<n))
        e=[rng.randrange(8)==0 for _ in A] if case<2 else [rng.randrange(2) for _ in A]
        y=[(sum(a*b for a,b in zip(row,s))%2)^t for row,t in zip(A,e)]
        for w in product(range(2),repeat=n):
            d=CNF(w);res=[d.xor(d.parity([j for j,b in enumerate(row)if b]),d.one if yi else d.zero) for row,yi in zip(A,y)]
            d.require(d.count_ge(res,4*n+1),0)
            expected=sum(((sum(a*b for a,b in zip(row,w))%2)^yi)for row,yi in zip(A,y))<=4*n
            bits+=d.check(expected);checks+=1;positive+=expected
print('actual LPN historical Val',checks,'accepted',positive,'raw bits',bits)
# Exact SIS compression fiber bounds for deterministic invert-by-first-preimage;
# actual collision checker verifies individual distinct and equal hash.
fibers=originals=collisions=exact=0;native=0;nbits=0
for n,k in [(1,2),(1,3),(2,2)]:
    m=2*n*k;q=1<<k;X=list(product(range(2),repeat=m))
    for sample in range(10):
        A=[tuple(rng.randrange(q)for _ in range(m))for _ in range(n)]
        h=lambda x:tuple(sum(a*b for a,b in zip(row,x))%q for row in A)
        table={}
        for x in X:table.setdefault(h(x),x)
        assert len(table)<=q**n
        fibers+=len(table);originals+=len(X)
        for x in X:
            w=table[h(x)];same=x==w;exact+=same;collisions+=not same
            z=[a-b for a,b in zip(x,w)]
            assert all(sum(a*b for a,b in zip(row,z))%q==0 for row in A)
            assert sum(t*t for t in z)<=m
            if native<60 and (same or rng.randrange(4)==0):
                d=CNF(x+w);diff=d.zero
                for j in range(m):diff=d.OR(diff,d.xor(j,m+j))
                d.require(diff,1)
                for row in A:
                    a=d.mulsum(row,list(range(m)),k);b=d.mulsum(row,list(range(m,2*m)),k)
                    for u,v in zip(a,b):d.require(d.xor(u,v),0)
                nbits+=d.check(not same);native+=1
print('SIS originals',originals,'exact hits',exact,'collisions',collisions,'fiber cardinal sum',fibers,'actual Val',native,'raw bits',nbits)
