"""Finite controls for the injective padded-neighborhood and witness-row transport.
Toy H below uses direct finite generator evaluation plus tagged SAT verification;
it is NOT the full universal fixed verifier Cook--Levin compiler in the theorem.
All concrete SAT checks are the unchanged historical G2012 outer.val.
"""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw

def degree(i): return 1+i%4  # finite model of encoded clock exponent
def f(i,n): return (2**i)*((2*n+1)**degree(i))
def root_exact(x,k):
    lo,hi=0,x+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=x:lo=mid
        else:hi=mid
    return lo if lo**k==x else None
def decode(m):
    if m<=0:return None
    i=0
    while m%2==0: i+=1;m//=2
    r=root_exact(m,degree(i))
    if r is None or r<3 or r%2==0:return None
    return i,(r-1)//2

image_tests=set()
for i in range(12):
    for n in range(1,60):
        m=f(i,n);assert decode(m)==(i,n) and m not in image_tests
        image_tests.add(m)
        assert (n+2)**degree(i)<=m
        assert f(i,n+1)>m
for m in range(1,20000):
    d=decode(m)
    if d is not None: assert f(*d)==m

def gen(i,n):
    if (i+n)%11==0:return None # malformed raw
    if (i+n)%5==0:return ((),)
    if (i+n)%7==0:return ()
    v=n%4
    if n%3==0:return (((v,0),(v,1)),((v,1),))
    return (((0,(n+i)%2),(v,1)),((v,(n//2)%2),))
def old(i,n):
    C=gen(i,n)
    return bytearray([1,0,1,1]) if C is None else bytes(raw.encode(C))
def toy_H(m):
    d=decode(m)
    if d is None:return bytes(raw.encode(((),))),0,()
    i,n=d; C=gen(i,n)
    if C is None:return bytes(raw.encode(((),))),0,()
    w=raw.width(C)
    tags=tuple(map(int,bin(m)[2:]))
    # Fixed concrete extra unit checking fields, forcing actual tag bits.
    B=C+tuple(((w+j,b),) for j,b in enumerate(tags))
    return bytes(raw.encode(B)),w,tags
def wit(j,i,n):
    C=gen(i,n)
    w=0 if C is None else raw.width(C)
    if j==0:return bytearray()
    if j==1:return bytes(raw.mark((0,)*w))
    if j==2:return bytes(raw.mark((1,)*w))
    if j==3:return bytes(raw.mark(tuple((n+k)%2 for k in range(w))))
    return bytes(raw.mark(tuple((j+i+n+k*k)%2 for k in range(w))))
def lift(j,i,n):
    ow=wit(j,i,n)
    if not Q.val(old(i,n),ow):return bytearray()
    _,w,t=toy_H(f(i,n))
    return bytes(raw.mark(tuple(Q.unmark(ow))+t))
tests=rows=reverse=0
for i in range(5):
    for j in range(7):
        S=[n for n in range(1,45) if n%(i+2)!=0]
        S2=[n for n in S if n%3!=0]
        B=[n for n in S2 if Q.val(old(i,n),wit(j,i,n))]
        A=[]
        for n in S2:
            H,w,t=toy_H(f(i,n));a=lift(j,i,n)
            assert Q.val(old(i,n),wit(j,i,n))==Q.val(H,a)
            tests+=1
            if Q.val(H,a):
                A.append(f(i,n))
                p=bytes(raw.mark(tuple(Q.unmark(a))[:w]))
                assert Q.val(old(i,n),p)
                reverse+=1
        assert A==[f(i,n) for n in B] and len(A)==len(B)
        rows+=1
print('injective padded image controls',len(image_tests),'decoding controls',19999)
print('unchanged historical Val row transports',tests,'genuine target-to-source projections',reverse,'exact finite count rows',rows)
