"""Unbounded unitriangular state on the actual padded code clock."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2673_C2680'/'D2674')]
from finite_state import *
from functools import lru_cache

def mul3(x,y):
    a,b,c=x;u,v,w=y
    return a+u,b+v,c+w+a*v
I3=(0,0,0)
def eval3(f,x):
    aa,a0,bb,b0,cc,ab,ca,cb,c0=f;a,b,c=x
    return aa*a+a0,bb*b+b0,cc*c+ab*a*b+ca*a+cb*b+c0
def pointwise(f,g):
    aa,a0,bb,b0,cc,ab,ca,cb,c0=f
    AA,A0,BB,B0,CC,AB,CA,CB,C0=g
    return aa+AA,a0+A0,bb+BB,b0+B0,cc+CC,ab+AB+aa*BB,ca+CA+aa*B0,cb+CB+a0*BB,c0+C0+a0*B0
def pull(f,t):
    aa,a0,bb,b0,cc,ab,ca,cb,c0=f;a,b,c=t
    return aa,a0+aa*a,bb,b0+bb*b,cc,ab,ca+cc*b+ab*b,cb+ab*a,c0+cc*c+ab*a*b+ca*a+cb*b

class Tri:
    def __init__(self,t0,t1):self.T=(t0,t1)
    @lru_cache(None)
    def poly(self,d):
        if d==0:return (2,0,2,0,2,1,0,0,0)
        f=self.poly(d-1)
        return pointwise(pull(f,self.T[1]),pull(f,self.T[0]))
    def block(self,d,A):return eval3(self.poly(d),A)
    def prefix(self,p,w):
        A=I3
        for j in reversed(range(w)):A=mul3(A,self.T[p>>j&1])
        return A
    def ge(self,d,A,lo):
        acc=I3
        for j in reversed(range(d)):
            b=(lo>>j)&1
            if not b:acc=mul3(acc,self.block(j,mul3(A,self.T[1])))
            A=mul3(A,self.T[b])
        return mul3(acc,mul3(A,A))
    def rang(self,lo,hi,w):
        ans=I3
        for b,h,d in blocks(hi):
            if lo>=h:continue
            A=self.prefix(b>>d,w-d)
            ans=mul3(ans,self.block(d,A) if lo<=b else self.ge(d,A,lo-b))
        return ans

def sumones(p):
    if p<0:return 0
    m=p+1
    return sum((m>>(j+1))*(1<<j)+max(0,(m% (1<<(j+1)))-(1<<j)) for j in range(m.bit_length()))

def vec_sub(d,A,B,z,o):
    # exact low unsigned difference and no-borrow flag
    C=[d.neg(b) for b in B]
    c=o;out=[]
    for a,b in zip(A,C):
        u=d.xor(a,b)
        out.append(d.xor(u,c))
        c=d.bor(d.band(a,b),d.band(u,c))
    return out,c

def ge_vec(d,A,B,z,o):
    # lexicographic unsigned compare, higher bits override lower.
    v=o
    for a,b in zip(A,B):v=choose(d,d.xor(a,b),a,v)
    return v

def sumones_vec(d,p,w,W,z,o):
    """Inclusive popcount sum over [0,p] from w-bit p (not table)."""
    m,_=addConst(d,p+[z],1,z,o);tot=[z]*W
    for j in range(w+1):
        hi=([z]*j+m[j+1:]+[z]*W)[:W]
        lo=[d.band(m[j],x) for x in m[:j]]+[z]*(W-j)
        tot,_=addVec(d,tot,hi,z)
        tot,_=addVec(d,tot,lo,z)
    return tot

def majority_table(N,G,ell,h,low,actual_length):
    w=(N+G).bit_length();P=2*w*h;H=2*w*G
    assert H<=1<<ell and actual_length<=H and actual_length>P
    W=ell+3;d=DAG(N);z,o=const_pair(d);addr=list(range(ell))
    quot,rem=divConst(d,addr,w,z,o)
    row=quot[1:]+[z];parent,_=addConst(d,row,N-1,z,o);parent=parent[:w]
    top=N+G-2;bottom=N+h-1
    S=sumones_vec(d,parent,w,W,z,o)
    diff,_=vec_sub(d,constant_vec(sumones(top),W,z,o),S,z,o)
    cnt=([z]+diff)[:W] # higher complete row fields, each twice
    allp=[z]*W;high=[z]*W
    for j,p in enumerate(parent):
        high,_=addVec(d,high,[d.band(p,guard_lt(d,rem,j+1,z,o))]+[z]*(W-1),z)
        allp,_=addVec(d,allp,[p]+[z]*(W-1),z)
    cnt,_=addVec(d,cnt,high,z)
    allp=[d.band(d.neg(quot[0]),v) for v in allp]
    cnt,_=addVec(d,cnt,allp,z)
    twice=([z]+cnt)[:W]
    length,_=vec_sub(d,constant_vec(actual_length,W,z,o),addr+[z]*(W-ell),z,o)
    val=ge_vec(d,twice,length,z,o)
    out=d.band(val,d.band(d.neg(guard_lt(d,addr,P,z,o)),guard_lt(d,addr,actual_length,z,o)))
    higher=2*(sumones(top)-sumones(bottom-1))
    for j in range(P):
        if 2*(higher+(low>>j).bit_count())>=actual_length-j:
            out=d.bor(out,guard_eq(d,addr,j,z,o))
    return d,d.band(out,o)

def mulvec_low(d,A,B,W,z):
    out=[z]*W
    for j,b in enumerate(B[:W]):
        row=([z]*j+[d.band(a,b) for a in A[:W-j]]+[z]*W)[:W]
        out,_=addVec(d,out,row,z)
    return out

class TriCompiler:
    """Three-dimensional unitriangular integer state, actual NAND words."""
    def __init__(self,d,T,W,z,o):
        self.d=d;self.T=T;self.W=W;self.z=z;self.o=o
    def v(self,n):return constant_vec(n,self.W,self.z,self.o)
    def const(self,t):return tuple(self.v(c) for c in t)
    def add(self,a,b):return addVec(self.d,a,b,self.z)[0]
    def plus(self,a,b):return tuple(self.add(x,y) for x,y in zip(a,b))
    def mul(self,A,B):
        a,b,c=A;u,v,w=B
        cross=mulvec_low(self.d,a,v,self.W,self.z)
        return self.add(a,u),self.add(b,v),self.add(self.add(c,w),cross)
    def select(self,s,A,B):
        return tuple([choose(self.d,s,a,b) for a,b in zip(x,y)] for x,y in zip(A,B))
    def step(self,A,bit):
        # Fixed T0=(1,0,0), T1=(0,1,0) for counts of ordered 01.
        assert self.T.T==((1,0,0),(0,1,0))
        a,b,c=A
        return self.select(bit,(a,self.add(b,self.v(1)),self.add(c,a)),(self.add(a,self.v(1)),b,c))
    def block(self,d,A):
        f=self.T.poly(d);aa,a0,bb,b0,cc,ab,ca,cb,c0=f;a,b,c=A
        def sc(x,k):return mul_const(self.d,x,k,self.W,self.z)
        av=self.add(sc(a,aa),self.v(a0));bv=self.add(sc(b,bb),self.v(b0))
        cv=sc(c,cc)
        if ab:cv=self.add(cv,sc(mulvec_low(self.d,a,b,self.W,self.z),ab))
        if ca:cv=self.add(cv,sc(a,ca))
        if cb:cv=self.add(cv,sc(b,cb))
        return av,bv,self.add(cv,self.v(c0))
    def ge(self,d,A,lo):
        acc=self.const(I3)
        for j in reversed(range(d)):
            A1=self.step(A,self.o);A0=self.step(A,self.z)
            acc=self.select(lo[j],acc,self.mul(acc,self.block(j,A1)))
            A=self.select(lo[j],A1,A0)
        return self.mul(acc,self.mul(A,A))
    def rang(self,lo,hi,w):
        ans=self.const(I3)
        if hi<0:return ans
        for b,h,d in blocks(hi):
            A=self.T.prefix(b>>d,w-d)
            part=self.ge(d,self.const(A),lo)
            full=self.const(self.T.block(d,A))
            nonempty=guard_lt(self.d,lo,h,self.z,self.o)
            whole=guard_lt(self.d,lo,b+1,self.z,self.o)
            v=self.select(whole,full,part)
            ans=self.mul(ans,self.select(nonempty,v,self.const(I3)))
        return ans

def ordered_table(N,G,ell,h,low,L):
    """Output 2*#01 >= #0*#1 on each significant prefix.
    Native U3 symbolic block compiler for actual noncommutative state."""
    w=(N+G).bit_length();P=2*w*h;H=2*w*G;top=N+G-2;bottom=N+h-1
    assert P<L<=H<=1<<ell
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell));W=2*ell+7
    T=Tri((1,0,0),(0,1,0));C=TriCompiler(d,T,W,z,o)
    # Skip true top leading zeros; process significant high field then
    # all of duplicate low field to initialize below top row.
    init=mul3(T.prefix(top,top.bit_length()),T.prefix(top,w))
    quot,rem=divConst(d,addr,w,z,o)
    parent,_=addConst(d,quot[1:]+[z],N-1,z,o);parent=parent[:w]
    higher,_=addConst(d,parent,1,z,o)
    state=C.mul(C.const(init),C.rang(higher,top-1,w))
    # Special top row computed as explicit w*2-bit interval below.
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
    # True top row and low irregular output blocks are explicit poly ell.
    x=I3
    for j in reversed(range(topstart,L)):
        bit=(top>>(j%w))&1;x=mul3(x,T.T[bit])
        if 2*x[2]>=x[0]*x[1]:out=d.bor(out,guard_eq(d,addr,j,z,o))
    start=mul3(init,T.rang(bottom,top-1,w))
    for j in reversed(range(P)):
        start=mul3(start,T.T[(low>>j)&1])
        if 2*start[2]>=start[0]*start[1]:out=d.bor(out,guard_eq(d,addr,j,z,o))
    return d,d.band(out,o)
