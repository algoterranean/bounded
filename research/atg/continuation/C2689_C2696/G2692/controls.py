"""Exact affine carry jumps, short rational floor descriptors, and actual
repeated native word products (not empirical complexity hardness)."""
from fractions import Fraction as F
from random import Random
from itertools import product
from pathlib import Path
import sys, ast, importlib.util
R=Path(__file__).resolve().parents[2];rng=Random(2692)

def exact_coeff(B,r,d,c,n):
    D=(B-1)**2
    A=(r+n*d)*(B-1)-d*B
    H=D*c-r*(B-1)+d*B
    return D,A,H

def cutoff(B,H):
    j=0;p=1
    while p<=abs(H):p*=B;j+=1
    return j

def jump(B,r,d,c,n):
    D,A,H=exact_coeff(B,r,d,c,n)
    if n>=cutoff(B,H):return (A-(H<0))//D
    P=B**n
    return (A*P+H)//(D*P)

def inner(B,r,d,c,n,Q,x,y):
    D,A,H=exact_coeff(B,r,d,c,n)
    if n>=cutoff(B,H):return (D*(x+n*y)+A-(H<0))//(D*Q)
    P=B**n
    return ((D*(x+n*y)+A)*P+H)//(D*Q*P)

def short_descriptor(ys):
    """Construct sample from actual floor sequence; inference of exact
    sequence from hidden inputs not required in source enumeration."""
    n=len(ys)
    if n==0:return (0,0,1)
    if n==1:return (0,2*ys[0]+1,2)
    L=None;U=None
    for i in range(n):
      for j in range(i+1,n):
        a=F(ys[j]-ys[i]-1,j-i);b=F(ys[j]-ys[i]+1,j-i)
        L=a if L is None or a>L else L
        U=b if U is None or b<U else U
    assert L<U
    s=(L+U)/2
    lo=max(F(y)-s*i for i,y in enumerate(ys))
    hi=min(F(y+1)-s*i for i,y in enumerate(ys))
    assert lo<hi
    d=2*s.denominator;a=2*s.numerator
    b=int((lo+hi)*s.denominator)
    assert F(b,d)==(lo+hi)/2
    C=max(ys)
    assert 0<d<=4*n*n and abs(a)<=(C+1)*d and 0<=b<(C+1)*d
    assert all((a*i+b)//d==y for i,y in enumerate(ys))
    return a,b,d
def bits(desc):return sum(abs(z).bit_length()+1 for z in desc)

# Random valid increasing/decreasing affine columns and lower residue sums.
steps=shorts=0;maxcut=0
for _ in range(300):
    B=1<<rng.randrange(2,64);n=rng.randrange(1,90);C=rng.randrange(1,1000)
    d=rng.randrange(-B,B)
    r=rng.randrange(0,C*B)+max(0,-(n-1)*d)
    c0=rng.randrange(C+1);Q=1<<rng.randrange(0,B.bit_length()-1)
    y=rng.randrange(-Q,Q);x=rng.randrange(Q*C)+max(0,-(n-1)*y)
    D,A,H=exact_coeff(B,r,d,c0,0)
    cut=cutoff(B,H);maxcut=max(maxcut,cut)
    carry=c0;P=c0;etas=[]
    for j in range(n):
      D,A,H=exact_coeff(B,r,d,c0,j)
      assert D*P==A*B**j+H
      assert jump(B,r,d,c0,j)==carry
      eta=(x+j*y+carry)//Q
      assert inner(B,r,d,c0,j,Q,x,y)==eta
      if j>=cut:etas.append(eta)
      P+=(r+j*d)*B**j
      carry=(carry+r+j*d)//B
      steps+=1
    if etas: short_descriptor(etas);shorts+=1
print('signed affine accumulator steps',steps,'tail descriptors',shorts,'max correction prefix',maxcut)

def repeat(u,p,k):
    x=0
    for _ in range(k):x=(x<<p)|u
    return x
def cnt(k,K,L):return max(0,min(K,k+1)-max(0,k+1-L))
def segments(K,L):
    # c_k and c_{k-1} piecewise affine; split exact potential corners.
    cuts=sorted({0,1,K,K+1,L,L+1,K+L-1,K+L})
    return list(zip(cuts,cuts[1:]))

globalbits=oldbits=checks=descs=0;fresh=0
for case in range(22):
    p=128 if case<6 else rng.randrange(4,64)
    K=257 if case<6 else rng.randrange(2,80)
    L=311 if case<6 else rng.randrange(K,100)
    B=1<<p;u=rng.getrandbits(p);v=(2**(p-2)-1)//3 if p%2==0 else rng.getrandbits(p)
    T=u*v;a=T%B;b=T//B
    raw=[cnt(k,K,L)*a+cnt(k-1,K,L)*b for k in range(K+L)]
    X,Y=repeat(u,p,K),repeat(v,p,L);P=X*Y
    assert sum(z*B**j for j,z in enumerate(raw))==P
    t=rng.randrange(p);l=rng.randrange(1,p-t+1);Q=1<<t;M=1<<l
    c=0
    for j0,j1 in segments(K,L):
        if j0>=K+L:continue
        j1=min(j1,K+L);n=j1-j0
        if not n:continue
        r=raw[j0];d=(raw[j0+1]-r) if n>1 else 0
        local=[cnt(k,K,L)*(a%Q)+cnt(k-1,K,L)*(b%Q) for k in range(j0,j1)]
        x=local[0];y=local[1]-x if n>1 else 0
        assert raw[j0:j1]==[r+d*j for j in range(n)]
        assert local==[x+y*j for j in range(n)]
        c0=c;_,_,H=exact_coeff(B,r,d,c0,0);C=2*min(K,L)
        J=min(n,4+(C+1).bit_length())  # actual uniform no hidden H
        assert n==J or B**J>abs(H)
        true=[]
        for j in range(n):
            assert jump(B,r,d,c0,j)==c
            eta=(local[j]+c)//Q
            assert 0<=eta<=2*min(K,L) and eta==inner(B,r,d,c0,j,Q,x,y)
            true.append(eta)
            out=(cnt(j0+j,K,L)*((a//Q)%M)+cnt(j0+j-1,K,L)*((b//Q)%M)+eta)%M
            assert out==(P>>(p*(j0+j)+t))%M
            c=(c+raw[j0+j])//B
            checks+=1
        # One short carry descriptor for entire remaining affine column segment.
        bound=2*min(K,L);cost=bound.bit_length()
        oldbits+=n*cost
        globalbits+=J*cost;fresh+=J
        if true[J:]:
            desc=short_descriptor(true[J:]);globalbits+=bits(desc);descs+=1
            assert all((desc[0]*i+desc[1])//desc[2]==v for i,v in enumerate(true[J:]))
print('actual repeated product windows',checks,'segment descriptors',descs,'direct prefix carry labels',fresh,
      'per-window label bits',oldbits,'example global descriptor bits',globalbits)

# Fixed finite-state marked automaton over an actually repeated block.
# For each interior marked block, both external block powers have periodic
# states; check actual full marked scan and periodic middle output.
def application(T,s):return T[s]
def run(maps,seq,s=0):
    for x in seq:s=maps[x][s]
    return s
automata=0
for _ in range(40):
    q=rng.randrange(2,5);p=rng.randrange(3,12);K=100
    T=[tuple(rng.randrange(q) for _ in range(q)) for _ in range(4)]
    block=[rng.randrange(2) for _ in range(p)]
    U=tuple(run(T,block,s) for s in range(q))
    seq=[];seen={};Fmap=tuple(range(q))
    while Fmap not in seen:
        seen[Fmap]=len(seq);seq.append(Fmap);Fmap=tuple(U[s] for s in Fmap)
    transient=seen[Fmap];period=len(seq)-transient
    base=block*K;out=[]
    for j in range(len(base)):
      s=0
      for i,b in enumerate(base):s=T[b+2*(i==j)][s]
      out.append(s%2)
    words=[out[i*p:(i+1)*p] for i in range(K)]
    assert all(words[k]==words[k+period] for k in range(transient,K-transient-period))
    automata+=1
print('actual repeated-clock marked finite automata periodic checks',automata)
