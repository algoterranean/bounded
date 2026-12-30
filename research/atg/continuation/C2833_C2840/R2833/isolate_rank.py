"""Actual native raw constraints for a toy noninjective function and affine hash.
Finite controls calibrate the generic OWF reduction; no toy hardness claim."""
from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'recovered'/'C1130_exact_decision_wrapper'))
from native_wrapper1130 import encode_formula,raw_verify
class Circuit:
    def __init__(self,n):
        self.n=n;self.ops=[];self.F=[]
    def gate(self,inp,fn):
        j=self.n+len(self.ops);self.ops.append((tuple(inp),fn))
        for args in product((0,1),repeat=len(inp)):
            bad=1-fn(*args)
            self.F.append([(i,not a) for i,a in zip(inp,args)]+[(j,not bad)])
        return j
    def unit(self,j,b):self.F.append([(j,bool(b))])
    def evaluate(self,x):
        v=list(x)
        for inp,fn in self.ops:v.append(fn(*(v[i] for i in inp)))
        return tuple(v)
    def finish(self):
        flag=self.gate([],lambda:1);self.unit(flag,1)
        if (self.n+len(self.ops))%2:
            dummy=self.gate([],lambda:0);self.unit(dummy,0)
        N=self.n+len(self.ops)
        self.F.append([(i,True) for i in range(N)]+[(flag,False)])
        return N
def f(x):return (x[0]^x[1],x[2]&x[3])
def hashv(A,b,x):return tuple(sum(a*t for a,t in zip(row,x))%2^v for row,v in zip(A,b))
def build(y,A,b):
    C=Circuit(4)
    p=C.gate([0,1],lambda a,b:a^b);q=C.gate([2,3],lambda a,b:a&b)
    C.unit(p,y[0]);C.unit(q,y[1])
    for row,offset in zip(A,b):
        ids=[i for i,v in enumerate(row) if v]
        if not ids:z=C.gate([],lambda:0)
        else:
            z=ids[0]
            for i in ids[1:]:z=C.gate([z,i],lambda a,b:a^b)
        C.unit(z,offset)
    N=C.finish()
    return C,N,encode_formula(C.F)
def rank(rows,p):
    B={}
    for row in rows:
        v=list(row)
        for j,w in sorted(B.items()):
            c=v[j];v=[(a-c*b)%p for a,b in zip(v,w)]
        if any(v):
            j=next(i for i,x in enumerate(v) if x)
            B[j]=[x*pow(v[j],-1,p)%p for x in v]
    return len(B)
r=Random(2833);rawchecks=isolated=rankchecks=0
xs=list(product((0,1),repeat=4))
for y in product((0,1),repeat=2):
    for _ in range(64):
        k=r.randrange(1,7);A=[tuple(r.randrange(2) for _ in range(4)) for _ in range(k)]
        b=tuple(r.randrange(2) for _ in range(k))
        C,N,F=build(y,A,b);outs=set();good=[]
        assert N%2==0
        for x in xs:
            w=C.evaluate(x);valid=f(x)==y and not any(hashv(A,b,x))
            assert bool(raw_verify(F,w))==valid
            assert not raw_verify(F,(0,)*N)
            outs.add(w if valid else (0,)*N)
            if valid:good.append(x)
            rawchecks+=1
        if len(good)==1:
            isolated+=1;assert len(outs)==2
            for p in (2,3):
                for cut in [slice(None),slice(0,N//2),slice(N//2,None)]:
                    assert rank([w[cut] for w in outs],p)<=1;rankchecks+=1
# Exhaustive pairwise-independent affine hashes on two-bit input.
domain=list(product((0,1),repeat=2));pairs=iso=0
for k in range(1,4):
    hs=[(tuple(rows),off) for rows in product(domain,repeat=k) for off in product((0,1),repeat=k)]
    for x,z in combinations(domain,2):
        cnt={}
        for A,b in hs:
            pair=(hashv(A,b,x),hashv(A,b,z));cnt[pair]=cnt.get(pair,0)+1
        assert len(cnt)==2**(2*k) and set(cnt.values())=={len(hs)//2**(2*k)}
        pairs+=1
    for j in range(1,len(domain)+1):
        mu=Fraction(j,2**k)
        if not Fraction(1,4)<=mu<=Fraction(1,2):continue
        for S in combinations(domain,j):
            cnt=sum(sum(not any(hashv(A,b,x)) for x in S)==1 for A,b in hs)
            assert Fraction(cnt,len(hs))>=mu-mu*mu>=Fraction(3,16)
            iso+=1
print('actual raw Tseitin verifier controls',rawchecks,'isolated rank-one fixtures',isolated,'mixed rank checks',rankchecks)
print('exhaustive pairwise hash pair checks',pairs,'isolation lower bound cases',iso)
