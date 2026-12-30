"""Actual finite-tier long-record upgrade and independent sparse P-mask barrier controls."""
from pathlib import Path
from itertools import product
from collections import Counter
import sys
cont=Path(__file__).resolve().parents[2]
# Reuse actual historical native physical counter constructor, not old checks.
src=cont/'C2329_C2336/R2329/check.py';S={'__file__':str(src)}
exec(src.read_text().split('bits=trials=packets=0')[0],S)
Q,N,P=S['Q'],S['N'],S['P'];make=S['make']

def gtoy(n):
    b=n.bit_length()-1
    return b,Q.mark(N.encode_formula(tuple(((i,1),) for i in range(b))))
def real_packet(E,ep,u,F,b):
    q,rs=ep;raw=tuple(Q.unmark(F));d=len(Q.unmark(u))
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    H=[P.snap(M)]
    while M.s<q:M.step();H.append(P.snap(M))
    T=4*(1<<b)+b
    assert M.t==T and M.s==q+1 and T<=(len(raw)+2)**d
    z=Q.packet(P.build(E,raw,H,d,None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    trace=P.shape(q,len(raw),T);clock=(d+1)*(T+1)+1
    assert len(z)==2*(T.bit_length()+1+trace+clock+1)+6
    return T,z

def W1(E,u):
    n=len(Q.unmark(u));_,F=gtoy(n);return F,bytearray()
def W2(E,u,z):
    n=len(Q.unmark(u));b,F=gtoy(n)
    tries=0
    for i in range(min(len(z),1<<b)):
        w=Q.mark(tuple(map(int,format(i,f'0{b}b'))));tries+=1
        if Q.val(F,w):return F,w,tries
    return F,bytearray(),tries

packets=bits=tries=capmiss=0
for n in (8,16,32):
    b,F=gtoy(n);E,ep,_=make(b,Q.unmark(F));u=Q.mark((1,)*n)
    F1,w0=W1(E,u);assert F1==F and not Q.val(F,w0)
    T,z=real_packet(E,ep,u,F,b)
    F2,w,k=W2(E,u,z);assert F2==F and Q.val(F,w) and not Q.qcheck(E,u,F,w,z,ep)
    # Exact lower gate for producing explicit full physical record: cannot finish
    # a capped prefix replay if charged cap < actual packet bit length.
    misses=[a for a in range(1,5) if (n+2)**a < len(z)]
    assert misses
    capmiss+=len(misses);packets+=1;bits+=len(z);tries+=k
    print('actual unary degree',n,'toy width',b,'real T',T,'record bits',len(z),'low cap misses',misses,'late trials',k,flush=True)
print('actual long-record native Q',packets,'bits',bits,'late literal Val trials',tries,'exact cap lower gate',capmiss,flush=True)
# Independent clock-threshold arithmetic for m=L^k, ε=a/b rational.
# Tests use log-length L directly, no astronomical unary n constructed.
horizon=0
for a,den in ((1,2),(2,3),(1,5),(3,4)):
    k=den//a+1;assert k*a>den
    for C in range(1,13):
        cutoff=(2*C+1)**den
        for L in (cutoff,cutoff+1,2*cutoff,10*cutoff):
            assert (L**k)**a>(C*(1+L))**den
            horizon+=1
print('exact log-power Kt horizon inequalities',horizon,flush=True)
# Finite priority mask calibration on explicit toy periodic deciders (not real
# all-P enumeration or literal common-SAT conflict rows).
# Monotone activation J(n), declared exponents synthetically fixed.
from math import isqrt
Nmax=20000
def ell(n):return max(1,(n+4).bit_length().bit_length()-1)
def J(n):return min(8,ell(n))
def accepts(j,n):return n%(j+2)==j%(j+2)
T={}
for j in range(1,J(Nmax)+1):
    T[j]=next(n for n in range(1,Nmax+1) if J(n)>=j)
excluded={}
for j,t in T.items():
    z=next(n for n in range(t,Nmax+1) if accepts(j,n))
    excluded[j]=z
Sset=set(range(1,Nmax+1))-set(excluded.values())
# Direct recomputation of active singleton-row membership in modest finite controls.
# For every activated j, its first qualifying accept is outside mask.
assert all(z not in Sset and accepts(j,z) for j,z in excluded.items())
prefixchecks=0
for N in (10,100,1000,Nmax):
    assert len([n for n in range(1,N+1) if n not in Sset])<=J(N);prefixchecks+=1
for n in list(range(1,150))+list(excluded.values()):
    active=range(1,J(n)+1)
    hit=False
    for j in active:
        t=T[j]
        if accepts(j,n) and not any(accepts(j,x) for x in range(t,n)):hit=True
    assert hit==(n not in Sset)
    prefixchecks+=1
print('finite singleton row priority mask controls',prefixchecks,'toy activated rows',len(T),
      'excluded length count',len(set(excluded.values())),'mask density numerator',len(Sset),'denominator',Nmax)
