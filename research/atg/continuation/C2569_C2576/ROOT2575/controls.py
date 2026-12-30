"""Actual historical marked raw time-prefix family, one-row witness update.
Finite toy cellular rule; no claimed E circuit lower bound from these tests."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
N=Q.N

def rule(a,b,c): return int(bool(a and not b)^bool(c))

def ix(x,t,j,T,cells): return (x*(T+1)+t)*cells+j

def build_source(m,T,cells,h):
    F=[]
    for x in range(1<<m):
        for j in range(cells):
            z=ix(x,0,j,T,cells)
            F.append([(z, (x>>j)&1 if j<m else 0)]*4)
        for t in range(T):
            for j in range(cells):
                a=ix(x,t,(j-1)%cells,T,cells)
                b=ix(x,t,j,T,cells)
                c=ix(x,t,(j+1)%cells,T,cells)
                y=ix(x,t+1,j,T,cells)
                for p in product((0,1),repeat=3):
                    if t<h: F.append([(a,1-p[0]),(b,1-p[1]),(c,1-p[2]),(y,rule(*p))])
                    else: F.append([(y,1),(y,0),(y,1),(y,0)])
    return F

def encode_source(F,V):
    padded=[]
    for cl in F:
        row=[]
        for v,b in cl: row.extend([(v,b),(2*V-1-v,1)])
        padded.append(row)
    padded.extend([[(v,0)] for v in range(V,2*V)])
    return bytes(Q.mark(N.encode_formula(padded)))

def read_lit(m,T,cells,h,cl,slot):
    per=cells*(1+8*T)
    x,r=divmod(cl,per)
    if r<cells:return ix(x,0,r,T,cells),((x>>r)&1 if r<m else 0)
    t,r=divmod(r-cells,8*cells)
    j,p=divmod(r,8)
    if t>=h:return ix(x,t+1,j,T,cells),int(slot%2==0)
    if slot==3:return ix(x,t+1,j,T,cells),rule(bool(p&4),bool(p&2),bool(p&1))
    return ix(x,t,(j+slot-1)%cells,T,cells),int(not bool(p&(4>>slot)))

def pin_prefix(V,j):return j*(V+5)+j*(j-1)//2

def token_lit(v,b,z):
    if z==0:return 2 if b else 3
    if z<=v+1:return 4
    assert z==v+2;return 5

def read_bit(m,T,cells,h,pos):
    V=(1<<m)*(T+1)*cells
    ncl=(1<<m)*cells*(1+8*T)
    pair=2*V+5
    width=2+4*pair
    rawtokens=ncl*width+pin_prefix(V,V)
    if pos==3*rawtokens:return 1
    i,bit=divmod(pos,3)
    if i<ncl*width:
        cl,z=divmod(i,width)
        if z==0:tok=0
        elif z==width-1:tok=1
        else:
            s,k=divmod(z-1,pair)
            v,b=read_lit(m,T,cells,h,cl,s)
            if k<v+3:tok=token_lit(v,b,k)
            else:tok=token_lit(2*V-1-v,1,k-(v+3))
    else:
        z=i-ncl*width
        lo,hi=0,V
        while lo+1<hi:
            mid=(lo+hi)//2
            if pin_prefix(V,mid)<=z:lo=mid
            else:hi=mid
        v=V+lo;k=z-pin_prefix(V,lo)
        if k==0:tok=0
        elif k==v+4:tok=1
        else:tok=token_lit(v,0,k-1)
    return (tok>>(2-bit))&1

def base_w(m,T,cells):
    V=(1<<m)*(T+1)*cells
    W=[0]*(2*V)
    for x in range(1<<m):
        for j in range(m):W[ix(x,0,j,T,cells)]=(x>>j)&1
    return W

def successor_lookup(W,m,T,cells,h,pos):
    V=(1<<m)*(T+1)*cells
    if pos>=V:return 0
    x,r=divmod(pos,(T+1)*cells);t,j=divmod(r,cells)
    if t==h+1:
        return rule(W[ix(x,h,(j-1)%cells,T,cells)],
                    W[ix(x,h,j,T,cells)],
                    W[ix(x,h,(j+1)%cells,T,cells)])
    return W[pos]

checks=raw_count=positives=updates=rejects=0
for m in (1,2):
    T=m+1;cells=m+2
    V=(1<<m)*(T+1)*cells
    W=base_w(m,T,cells)
    prev=None
    for h in range(T+1):
        src=build_source(m,T,cells,h)
        F=encode_source(src,V)
        if prev is not None:assert len(F)==len(prev)
        for pos,b in enumerate(F):
            assert read_bit(m,T,cells,h,pos)==b
            checks+=1
        assert Q.val(F,bytes(Q.mark(W)))
        positives+=1;raw_count+=len(src)+V
        bad=W.copy();bad[2*V-1]=1
        assert not Q.val(F,bytes(Q.mark(bad)));rejects+=1
        if h>0:
            bad=W.copy();bad[ix(0,h,0,T,cells)]^=1
            assert not Q.val(F,bytes(Q.mark(bad)));rejects+=1
        if h<T:
            Wnew=[successor_lookup(W,m,T,cells,h,p) for p in range(2*V)]
            # Independent full direct update only of the one new row.
            direct=W.copy()
            for x in range(1<<m):
                for j in range(cells):
                    direct[ix(x,h+1,j,T,cells)]=rule(W[ix(x,h,(j-1)%cells,T,cells)],W[ix(x,h,j,T,cells)],W[ix(x,h,(j+1)%cells,T,cells)])
            assert Wnew==direct
            updates+=2*V
            W=Wnew
        prev=F
print("actual marked raw indexed bit checks",checks)
print("actual source+pin clauses",raw_count)
print("historical Val accepted prefix witnesses",positives)
print("one-local-row update coordinate comparisons",updates)
print("historical Val wrong-row/pin rejections",rejects)
