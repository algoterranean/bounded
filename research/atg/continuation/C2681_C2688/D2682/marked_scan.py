"""Marked automaton on multiple aligned literal reply-code clocks."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2673_C2680'/'D2674')]
from finite_state import *
from itertools import product

def upper_blocks(lo,w):
    limit=1<<w;start=lo;out=[]
    while start<limit:
        s=(start&-start) if start else limit
        out.append((start,start+s,s.bit_length()-1));start+=s
    return list(reversed(out))

class MarkCompiler(Compiler):
    def le(self,d,A,hi):
        post=self.trans(self.m.I)
        for j in reversed(range(d)):
            A0=self.prefix_step(A,0);A1=self.prefix_step(A,1)
            post=self.select(hi[j],self.then(self.full(j,A0),post),post)
            A=self.select(hi[j],A1,A0)
        return self.then(self.then(A,A),post)
    def rang_hi(self,lo,hi,w):
        ans=self.trans(self.m.I)
        for b,h,d in upper_blocks(lo,w):
            A=self.m.prefix(b>>d,w-d)
            part=self.le(d,self.trans(A),hi)
            full=self.trans(self.m.block(d,A))
            nonempty=self.d.neg(guard_lt(self.d,hi,b,self.z,self.o))
            whole=self.d.neg(guard_lt(self.d,hi,h-1,self.z,self.o))
            r=self.select(whole,full,part)
            r=self.select(nonempty,r,self.trans(self.m.I))
            ans=self.then(ans,r)
        return ans
    def apply_bit(self,state,bit,Ts):
        a=self.apply(self.trans(Ts[0]),state);b=self.apply(self.trans(Ts[1]),state)
        return [choose(self.d,bit,y,x) for x,y in zip(a,b)]

def le_direct(m,d,A,hi):
    post=m.I
    for j in reversed(range(d)):
        b=hi>>j&1
        if b:post=then(m.block(j,then(A,m.T[0])),post)
        A=then(A,m.T[b])
    return then(then(A,A),post)

def rang_hi_direct(m,lo,hi,w):
    if lo>hi:return m.I
    ans=m.I
    for b,h,d in upper_blocks(lo,w):
        if hi<b:continue
        A=m.prefix(b>>d,w-d)
        ans=then(ans,m.block(d,A) if hi>=h-1 else le_direct(m,d,A,hi-b))
    return ans

def tuple_symbol(lows,j):return tuple((x>>j)&1 for x in lows)

def marked_table(N,G,ell,irregular,lows,tau,mu,initial,accept,q):
    """Bit j accepts DFA reading aligned original code tracks with j marked.
    lows are all literal low 2*w*irregular-bit integers (same h).
    tau/mu : tuple of input bits -> fixed state endomap.
    """
    r=len(lows);zero=(0,)*r;one0=(1,)*r
    m=Monoid(tau[zero],tau[one0]);assert m.q==q
    w=(N+G).bit_length();P=2*w*irregular;H=2*w*G
    assert H<=1<<ell and all(0<=x<1<<P for x in lows)
    top=N+G-2;bottom=N+irregular-1
    assert irregular<G
    d=DAG(N);z,o=const_pair(d);C=MarkCompiler(d,m,z,o);addr=list(range(ell))
    quot,rem=divConst(d,addr,w,z,o)
    parent,_=addConst(d,quot[1:]+[z],N-1,z,o);parent=parent[:w]
    higher,_=addConst(d,parent,1,z,o)
    lower,_=addConst(d,parent,(1<<w)-1,z,o)
    state=C.rang(higher,top,w)[initial]
    # Full high duplicate if the marked position is in low field.
    whole=state
    for j in reversed(range(w)):whole=C.apply_bit(whole,parent[j],m.T)
    state=[choose(d,quot[0],a,b) for a,b in zip(state,whole)]
    # High part of current field, excludes exact marked position.
    for j in reversed(range(w)):
        nxt=C.apply_bit(state,parent[j],m.T)
        active=guard_lt(d,rem,j,z,o)
        state=[choose(d,active,a,b) for a,b in zip(nxt,state)]
    # Actual marked symbol at offset rem.
    bit=z
    for j,a in enumerate(parent):bit=d.bor(bit,d.band(a,guard_eq(d,rem,j,z,o)))
    state=C.apply_bit(state,bit,[mu[zero],mu[one0]])
    # Low part of current field, excludes marked position.
    for j in reversed(range(w)):
        nxt=C.apply_bit(state,parent[j],m.T)
        active=d.neg(guard_lt(d,rem,j+1,z,o))
        state=[choose(d,active,a,b) for a,b in zip(nxt,state)]
    # Full low duplicate if marked position is in high field.
    whole=state
    for j in reversed(range(w)):whole=C.apply_bit(whole,parent[j],m.T)
    state=[choose(d,quot[0],a,b) for a,b in zip(whole,state)]
    state=C.apply(C.rang_hi(bottom,lower,w),state)
    # Apply all low irregular tracks (unmarked), a fixed transform.
    lowtrans=m.I
    for j in reversed(range(P)):lowtrans=then(lowtrans,tau[tuple_symbol(lows,j)])
    state=C.apply(C.trans(lowtrans),state)
    val=z
    for s,a in enumerate(accept):
        if a:val=d.bor(val,guard_eq(d,state,s,z,o))
    out=d.band(val,d.band(d.neg(guard_lt(d,addr,P,z,o)),guard_lt(d,addr,H,z,o)))
    # Marks inside low irregular block: polynomial finite explicit scans.
    start=m.rang(bottom,top,w)[initial]
    for j in range(P):
        s=start
        for a in reversed(range(P)):
            sym=tuple_symbol(lows,a);s=(mu if a==j else tau)[sym][s]
        if accept[s]:out=d.bor(out,guard_eq(d,addr,j,z,o))
    return d,d.band(out,o)
