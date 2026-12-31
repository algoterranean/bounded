"""Proof-bearing one-way NW-coordinate lift, actual marked ER and native Q."""
from pathlib import Path
import sys
from itertools import product
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3241_C3248'/'G3244'))
sys.path.insert(0,str(base/'C2537_C2544'/'R2537'))
from source3244 import *
from native_prefix import encode_proof,check_er_native

class Proof:
    def __init__(self,C,skip):self.db=list(map(frozenset,C));self.rec=[];self.skip=skip
    def add(self,C,r):self.db.append(frozenset(C));self.rec.append(r);return len(self.db)-1
    def res(self,i,j,p):
        assert p in self.db[i] and -p in self.db[j]
        C=(self.db[i]-{p})|(self.db[j]-{-p})
        return self.add(C,['s',i,j,p,sorted(C)])
    def rup(self,C):
        C=frozenset(C)
        for i,c in enumerate(self.db):
            if i!=self.skip and c<=C:
                return i if c==C else self.add(C,['w',i,sorted(C)])
        env={abs(l):l<0 for l in C};forced=[]
        while True:
            go=False
            for i,D in enumerate(self.db):
                if i==self.skip:continue
                if any(abs(x)in env and env[abs(x)]==(x>0)for x in D):continue
                free=[x for x in D if abs(x)not in env]
                if not free:
                    cur=i
                    for v,r in reversed(forced):
                        if -v in self.db[cur]:cur=self.res(cur,r,-v)
                    assert self.db[cur]<=C
                    return cur if self.db[cur]==C else self.add(C,['w',cur,sorted(C)])
                if len(free)==1:
                    v=free[0];env[abs(v)]=v>0;forced.append((v,i));go=True;break
            assert go,('RUP failed',C)

def signed(C):return [tuple(i+1 if v else -i-1 for i,v in row)for row in C]
def from_signed(C):return tuple(tuple((abs(i)-1,int(i>0))for i in row)for row in C)
def and_gate(i,j,z):return [(-z,i),(-z,j),(z,-i,-j)]
def xor_sgn(i,j,z):return [(i,j,-z),(i,-j,z),(-i,j,z),(-i,-j,-z)]

def coord_core(x,J,b,idx):
    C=[];a=[]
    for j,i in enumerate(idx):
        s=3*j;u,v=x[J[i][0]],x[J[i][1]]
        C+=xor_gate(s,s+1,s+2)+[((s,u),),((s+1,v),),((s+2,b[i]),)]
        a.extend((u,v,b[i]))
    return tuple(C),tuple(a)

def target(C,n):
    """F need not be equivalent: s=1 enables C, s=0 permits independent
    branch requiring z=1. Unconditional XOR/AND target gates are nontrivial."""
    s=n+1;z=n+2;y=n+3
    G=xor_sgn(1,2,z)+and_gate(z,3,y)
    F=[(-s,)+tuple(row)for row in signed(C)]+G+[(s,z)]
    return from_signed(F),G

def H(a):
    z=a[0]^a[1]
    return tuple(a)+(1,z,z&a[2])

def miter(C,n,F,G):
    """Actual ER proof: C & witness gate definitions & ¬Val(F,H)."""
    src=signed(C)+[(n+1,)]+G
    base=list(src);flags=[];j=n+3
    for clause in signed(F):
        j+=1;flags.append(j)
        # flag iff all actual substituted clause literals false
        base += [(-j,-l)for l in clause]+[(j,)+tuple(clause)]
    last=len(base);base.append(tuple(flags));P0=Proof(base,last)
    units=[P0.rup((-f,))for f in flags]
    cur=last
    for f,neg in zip(flags,units):
        if f in P0.db[cur]:cur=P0.res(cur,neg,f)
    assert not P0.db[cur]
    Fraw=tuple(N.encode_formula(from_signed(base)))+(1,)
    pr=encode_proof(P0.rec,cur);assert check_er_native(Fraw,pr)
    assert not check_er_native(Fraw,pr[:-1])
    return Fraw,pr,len(P0.rec)
