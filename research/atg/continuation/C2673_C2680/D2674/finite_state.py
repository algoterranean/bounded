"""Finite-state scan of literal historical duplicate-parent padded code."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2657_C2664'/'D2658')]
from sparse_compiler import *
from functools import lru_cache

def then(A,B):return tuple(B[a] for a in A)
class Monoid:
    def __init__(self,t0,t1):
        self.T=(tuple(t0),tuple(t1));self.q=len(t0);self.I=tuple(range(self.q))
        todo=[self.I];seen={self.I}
        while todo:
            a=todo.pop()
            for t in self.T:
                b=then(a,t)
                if b not in seen:seen.add(b);todo.append(b)
        self.maps=sorted(seen)
    @lru_cache(None)
    def block(self,d,A):
        if d==0:return then(A,A)
        return then(self.block(d-1,then(A,self.T[1])),self.block(d-1,then(A,self.T[0])))
    def prefix(self,p,width):
        A=self.I
        for j in reversed(range(width)):A=then(A,self.T[p>>j&1])
        return A
    def ge(self,d,A,lo):
        acc=self.I
        for j in reversed(range(d)):
            b=(lo>>j)&1
            if not b:acc=then(acc,self.block(j,then(A,self.T[1])))
            A=then(A,self.T[b])
        return then(acc,then(A,A))
    def rang(self,lo,hi,w):
        ans=self.I
        if lo>hi:return ans
        for b,h,d in blocks(hi):
            if lo>=h:continue
            A=self.prefix(b>>d,w-d)
            ans=then(ans,self.block(d,A) if lo<=b else self.ge(d,A,lo-b))
        return ans

def blocks(hi):
    h=hi+1
    while h:
        s=h&-h;b=h-s
        yield b,h,s.bit_length()-1
        h=b

class Compiler:
    def __init__(self,d,m,z,o):
        self.d=d;self.m=m;self.z=z;self.o=o
        self.sw=max(1,(m.q-1).bit_length())
    def state(self,a):return constant_vec(a,self.sw,self.z,self.o)
    def trans(self,A):return [self.state(a) for a in A]
    def select(self,c,A,B):return [[choose(self.d,c,a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
    def apply(self,A,s):
        if self.m.q==2:return [choose(self.d,s[0],A[1][0],A[0][0])]
        out=[self.z]*self.sw
        for a,row in enumerate(A):
            g=guard_eq(self.d,s,a,self.z,self.o)
            out=[self.d.bor(x,self.d.band(g,y)) for x,y in zip(out,row)]
        return out
    def then(self,A,B):return [self.apply(B,s) for s in A]
    def prefix_step(self,A,t):return self.then(A,self.trans(self.m.T[t]))
    def full(self,d,A):
        out=[[self.z]*self.sw for _ in range(self.m.q)]
        flat=[b for row in A for b in row]
        for C in self.m.maps:
            enc=sum(c<<(i*self.sw) for i,c in enumerate(C))
            g=guard_eq(self.d,flat,enc,self.z,self.o)
            target=self.m.block(d,C)
            for i,a in enumerate(target):
                for j in range(self.sw):
                    if a>>j&1:out[i][j]=self.d.bor(out[i][j],g)
        return out
    def ge(self,d,A,lo):
        acc=self.trans(self.m.I)
        for j in reversed(range(d)):
            A1=self.prefix_step(A,1);A0=self.prefix_step(A,0)
            add=self.full(j,A1)
            acc=self.select(lo[j],acc,self.then(acc,add))
            A=self.select(lo[j],A1,A0)
        return self.then(acc,self.then(A,A))
    def rang(self,lo,hi,w):
        ans=self.trans(self.m.I)
        for b,h,d in blocks(hi):
            A=self.m.prefix(b>>d,w-d)
            part=self.ge(d,self.trans(A),lo)
            full=self.trans(self.m.block(d,A))
            empty=guard_lt(self.d,lo,h,self.z,self.o)
            whole=guard_lt(self.d,lo,b+1,self.z,self.o)
            r=self.select(whole,full,part)
            r=self.select(empty,r,self.trans(self.m.I))
            ans=self.then(ans,r)
        return ans

def transducer_table(N,G,ell,irregular,low,m,initial,emit):
    """Original clock padded to physical width, leading zero convention:
    delta0(initial)=initial and emit(initial)=0 (or augmented sentinel)."""
    assert m.T[0][initial]==initial and not emit[initial]
    w=(N+G).bit_length();P=2*w*irregular;H=2*w*G
    assert H<=1<<ell
    top=N+G-2;bottom=N+irregular-1
    d=DAG(N);z,o=const_pair(d);c=Compiler(d,m,z,o);addr=list(range(ell))
    quot,rem=divConst(d,addr,w,z,o)
    row=quot[1:]+[z]
    parent,_=addConst(d,row,N-1,z,o);parent=parent[:w]
    lo,_=addConst(d,parent,1,z,o)
    state=c.rang(lo,top,w)[initial]
    # Execute the duplicate high field before the low field, if needed.
    whole=state
    for j in reversed(range(w)):
        a=c.apply(c.trans(m.T[0]),whole);b=c.apply(c.trans(m.T[1]),whole)
        whole=[choose(d,parent[j],b0,a0) for a0,b0 in zip(a,b)]
    state=[choose(d,quot[0],a,b) for a,b in zip(state,whole)]
    # Execute exactly the prefix of the containing field down to offset.
    for j in reversed(range(w)):
        a=c.apply(c.trans(m.T[0]),state);b=c.apply(c.trans(m.T[1]),state)
        nxt=[choose(d,parent[j],b0,a0) for a0,b0 in zip(a,b)]
        active=guard_lt(d,rem,j+1,z,o)
        state=[choose(d,active,a,b) for a,b in zip(nxt,state)]
    bit=z
    for s,val in enumerate(emit):
        if val:bit=d.bor(bit,guard_eq(d,state,s,z,o))
    out=d.band(bit,d.band(d.neg(guard_lt(d,addr,P,z,o)),guard_lt(d,addr,H,z,o)))
    # Low irregular section, computed by one ordinary finite scan after
    # all regular rows; it is only poly(ell) physical bits.
    state0=m.rang(bottom,top,w)[initial]
    for j in reversed(range(P)):
        state0=m.T[(low>>j)&1][state0]
        if emit[state0]:out=d.bor(out,guard_eq(d,addr,j,z,o))
    return d,d.band(out,o)

def parity_table(N,G,ell,irregular,low):
    """Special cheap involution case: all completed doubled fields cancel."""
    w=(N+G).bit_length();P=2*w*irregular;H=2*w*G
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell))
    quot,rem=divConst(d,addr,w,z,o)
    parent,_=addConst(d,quot[1:]+[z],N-1,z,o);parent=parent[:w]
    high=z;allp=z
    for j,p in enumerate(parent):
        high=d.xor(high,d.band(p,guard_lt(d,rem,j+1,z,o)))
        allp=d.xor(allp,p)
    bit=d.xor(high,d.band(allp,d.neg(quot[0])))
    out=d.band(bit,d.band(d.neg(guard_lt(d,addr,P,z,o)),guard_lt(d,addr,H,z,o)))
    for j in range(P):
        if (low>>j).bit_count()%2:out=d.bor(out,guard_eq(d,addr,j,z,o))
    return d,d.band(out,o)
