"""Unitriangular left-cancellation removes repeated interval path searches."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2689_C2696'/'D2690')]
from affine_scan import *

def cancel3(P,F):
    a0,b0,c0=P;A,B,C=F
    a=A-a0;b=B-b0;c=C-c0-a0*b
    assert min(a,b,c)>=0
    return a,b,c

def fast_range(T,lo,hi,w):
    A=T.ge(w,I3,lo)
    P=T.ge(w,I3,hi+1) if hi+1<(1<<w) else I3
    return cancel3(P,A)

class SlimTri(TriCompiler):
    """Different widths for linear and quadratic entries, narrow word prefixes."""
    def __init__(self,d,T,W,z,o):
        super().__init__(d,T,W,z,o)
        self.L=(W-7)//2+3
    def v(self,n):return constant_vec(n,self.L,self.z,self.o)
    def vc(self,n):return constant_vec(n,self.W,self.z,self.o)
    def const(self,t):return self.v(t[0]),self.v(t[1]),self.vc(t[2])
    def add(self,a,b):
        assert len(a)==len(b)
        return addVec(self.d,a,b,self.z)[0]
    def sub(self,a,b):
        assert len(a)==len(b)
        return vec_sub(self.d,a,b,self.z,self.o)[0]
    def widen(self,a,W):return (a+[self.z]*W)[:W]
    def mul(self,A,B):
        a,b,c=A;u,v,w=B
        cross=mulvec_low(self.d,a,v,self.W,self.z)
        return self.add(a,u),self.add(b,v),self.add(self.add(c,w),cross)
    def step(self,A,bit):
        a,b,c=A
        return self.select(bit,(a,self.add(b,self.v(1)),self.add(c,self.widen(a,self.W))),(self.add(a,self.v(1)),b,c))
    def block(self,d,A):
        # Prefix A entries fit in O(log w) bits; coefficients are wide.
        f=self.T.poly(d);aa,a0,bb,b0,cc,ab,ca,cb,c0=f;a,b,c=A
        aw=max(1,(self.wordw+1).bit_length());cw=2*aw
        a=a[:aw];b=b[:aw];c=c[:cw]
        def sc(x,k,W):return mul_const(self.d,x,k,W,self.z)
        av=self.add(sc(a,aa,self.L),self.v(a0))
        bv=self.add(sc(b,bb,self.L),self.v(b0))
        cv=sc(c,cc,self.W)
        if ab:cv=self.add(cv,sc(mulvec_low(self.d,a,b,2*aw,self.z),ab,self.W))
        if ca:cv=self.add(cv,sc(a,ca,self.W))
        if cb:cv=self.add(cv,sc(b,cb,self.W))
        return av,bv,self.add(cv,self.vc(c0))
    def rang(self,lo,hi,w):
        self.wordw=w
        F=self.ge(w,self.const(I3),lo)
        P=self.T.ge(w,I3,hi+1) if hi+1<(1<<w) else I3
        a=self.sub(F[0],self.v(P[0]));b=self.sub(F[1],self.v(P[1]))
        c=self.sub(self.sub(F[2],self.vc(P[2])),mul_const(self.d,b,P[0],self.W,self.z))
        return a,b,c

def ordered_multi(N,G,ell,h,lows,L):
    """OR of synchronized prior physical clocks, significant-bit prefix U3.
    Low irregular OR is literal; all high regular parent fields coincide."""
    w=(N+G).bit_length();P=2*w*h;H=2*w*G;top=N+G-2;bottom=N+h-1
    low=0
    for x in lows:low|=x
    assert P<L<=H<=1<<ell
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell));W=2*ell+7
    T=Tri((1,0,0),(0,1,0));C=SlimTri(d,T,W,z,o)
    init=mul3(T.prefix(top,top.bit_length()),T.prefix(top,w))
    quot,rem=divConst(d,addr,w,z,o)
    parent,_=addConst(d,quot[1:]+[z],N-1,z,o);parent=parent[:w]
    higher,_=addConst(d,parent,1,z,o)
    state=C.mul(C.const(init),C.rang(higher,top-1,w))
    whole=state
    for j in reversed(range(w)):whole=C.step(whole,parent[j])
    state=C.select(quot[0],state,whole)
    for j in reversed(range(w)):
        nxt=C.step(state,parent[j])
        state=C.select(guard_lt(d,rem,j+1,z,o),nxt,state)
    a,b,c=state
    twice=([z]+c)[:W];cross=mulvec_low(d,a,b,W,z)
    val=ge_vec(d,twice,cross,z,o)
    topstart=2*w*(G-1)
    out=d.band(val,d.band(d.neg(guard_lt(d,addr,P,z,o)),guard_lt(d,addr,topstart,z,o)))
    x=I3
    for j in reversed(range(topstart,L)):
        bit=(top>>(j%w))&1;x=mul3(x,T.T[bit])
        if 2*x[2]>=x[0]*x[1]:out=d.bor(out,guard_eq(d,addr,j,z,o))
    start=mul3(init,T.rang(bottom,top-1,w))
    for j in reversed(range(P)):
        start=mul3(start,T.T[(low>>j)&1])
        if 2*start[2]>=start[0]*start[1]:out=d.bor(out,guard_eq(d,addr,j,z,o))
    return d,d.band(out,o)
