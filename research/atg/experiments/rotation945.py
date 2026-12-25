#!/usr/bin/env python3
"""Exact finite rotation horizons, capped binary evaluation, stationary F2 cycles and Hankel rank.
No floats. Decimal ultra-Liouville comparison is capped before enormous next q exists.
"""
import random
from fractions import Fraction
rng=random.Random(945)
def cap_pow(b,e,cap):
    a=1;b=min(b,cap)
    while e:
        if e&1:a=min(a*b,cap)
        e//=2
        if e:b=min(b*b,cap)
    return a
def target(n,base=10,ultra=False):
    q=base;p=1;j=1;e=1
    while True:
        B=2*(n+1)*q
        K=B.bit_length()+1
        en=min((j+1)*e,K) if not ultra else cap_pow(base,q,K)
        if en>=K:break
        qn=cap_pow(base,en,B+1)
        if qn>B:break
        p=p*(qn//q)+1;q=qn;e=en;j+=1
    return (n+1)*p//q-n*p//q,j,q
def word(n,p,q):return (n+1)*p//q-n*p//q
def rank(cols):
    piv={};sel=[]
    for i,x in enumerate(cols):
        y=x
        while y:
            r=y.bit_length()-1
            if r in piv:y ^= piv[r]
            else:piv[r]=y;sel.append(i);break
    return len(piv),sel
# exact classical reference, independently materialized deep rational
qref=10**120; pref=sum(10**(120-e) for e in (1,2,6,24,120))
ref=lambda n:word(n,pref,qref)
count=0
for n in list(range(10000))+[rng.randrange(10**23) for _ in range(200)]:
    a,j,q=target(n);assert a==ref(n)
    assert q<=max(10,4*(n+1)**2)
    count+=1
horizon=0
for j,e,en in ((1,1,2),(2,2,6),(3,6,24)):
    q=10**e;p=sum(10**(e-x) for x in (1,2,6,24) if x<=e)
    H=10**en//(4*q)-1
    tests=list(range(min(H+1,3000)))+[rng.randrange(H+1) for _ in range(60)]
    for n in tests:
        assert word(n,p,q)==target(n)[0]==ref(n)
        horizon+=1
# literal small dense F2 matrix cycles and their Hankel-column rank
matrix=0;mins=0
for q,p in ((10,1),(100,11)):
    M=[[int(j==(i+1)%q) for j in range(q)] for i in range(q)]
    u=[1]+[0]*(q-1);v=[word(i,p,q) for i in range(q)]
    for n in range(2*q+1):
        assert sum(a*b for a,b in zip(u,v))%2==word(n,p,q)
        u=[sum(u[i]*M[i][j] for i in range(q))%2 for j in range(q)]
        matrix+=1
    cols=[sum(word(i+j,p,q)<<i for i in range(q+1)) for j in range(2*q+1)]
    assert rank(cols)[0]<=q
for d in range(1,31):
    cols=[sum(target(i+j)[0]<<i for i in range(d+1)) for j in range(2000)]
    r,sel=rank(cols)
    assert r==d+1 and rank([cols[j] for j in sel])[0]==d+1
    mins+=1
# rational lower gap with independently computed deep decimal truncation and a strict tail bound
dioph=0
for q in range(1,65):
    e=2;j=2;Q=100;P=11
    while Q<4*q:
        j+=1;e*=j;Q=10**e;P=sum(10**(e-x) for x in (1,2,6,24,120) if x<=e)
    for p in range(q+1):
        assert abs(Fraction(pref,qref)-Fraction(p,q))-Fraction(2,10**720)>Fraction(1,2*q*Q)
        dioph+=1
# Ultra-Liouville base2 scaled version: independent q3 reference = 2^65536.
# This checks two adaptive stages/cap rejection, without materializing astronomical q4.
Q3=1<<65536;P3=(1<<65535)+(1<<65532)+1
ultra=0
H2=Q3//64-1
for n in list(range(256))+[(1<<r)+rng.randrange(1000) for r in (20,100,1000,10000,65000)]+[H2-i for i in range(4)]:
    a,j,q=target(n,2,True)
    assert a==word(n,P3,Q3)
    ultra+=1
# actual base10 ultra slope, first correction at 10^{-10^10}, so capped next q never materialized here
for n in [0,1,9,10,(1<<100)+1,(1<<10000)+3]:
    a,j,q=target(n,10,True);assert (a,j,q)==(word(n,1,10),1,10)
    ultra+=1
# genuine arbitrary small F2 matrices versus the POW2 long-zero bound
pow2=0
for d in range(1,10):
    for _ in range(20):
        M=[rng.randrange(1<<d) for i in range(d)];v=rng.randrange(1<<d);u=rng.randrange(1<<d)
        fail=False
        for n in range(4*(d+1)):
            bit=(u&v).bit_count()%2;actual=int(n>0 and not n&(n-1))
            if bit!=actual:fail=True
            w=0
            for i in range(d):
                if (u>>i)&1:w^=M[i]
            u=w
        assert fail;pow2+=1
print('PASS',count,'classical exact bits;',horizon,'rational horizon checks;',matrix,'literal F2 matrix contractions;',mins,'full-rank minors;',dioph,'Diophantine gaps;',ultra,'capped ultra indices;',pow2,'POW2 mismatch checks')
# independently checked explicit finite factorizations and genuine inverse certificates
def mm(A,B):
    return [xor_rows(x,B) for x in A]
def xor_rows(x,B):
    out=0
    while x:
        k=(x&-x).bit_length()-1
        out^=B[k];x&=x-1
    return out
def inv(A):
    d=len(A);mask=(1<<d)-1
    H=[A[i]|(1<<(d+i)) for i in range(d)]
    for c in range(d):
        j=next(j for j in range(c,d) if (H[j]>>c)&1)
        H[c],H[j]=H[j],H[c]
        for j in range(d):
            if j!=c and (H[j]>>c)&1:H[j]^=H[c]
    assert [x&mask for x in H]==[1<<i for i in range(d)]
    return [x>>d for x in H]
def rows_from_cols(C,d):
    return [sum(((C[j]>>i)&1)<<j for j in range(len(C))) for i in range(d)]
def power(M,n):
    A=[1<<i for i in range(len(M))]
    while n:
        if n&1:A=mm(A,M)
        n//=2
        if n:M=mm(M,M)
    return A
factors=fast=certs=0
for q,p in ((10,1),(100,11)):
    M=[1<<((j+1)%q) for j in range(q)]
    v=sum(word(i,p,q)<<i for i in range(q))
    for trial in range(5):
        rows=[rng.randrange(200) for _ in range(8)]
        cols=[rng.randrange(200) for _ in range(9)]
        P=[power(M,i)[0] for i in rows] # explicit uM^i
        Qcols=[sum(((r&v).bit_count()%2)<<j for j,r in enumerate(power(M,n))) for n in cols] # actual M^n v
        Q=rows_from_cols(Qcols,q)
        B=mm(P,Q)
        assert B==[sum(word(i+j,p,q)<<l for l,j in enumerate(cols)) for i in rows];factors+=1
    for n in [0,1,2,1023,(1<<23)+3,(1<<100)+5,(1<<1000)+11]:
        assert (power(M,n)[0]&v).bit_count()%2==word(n,p,q);fast+=1
for d in range(1,31):
    cols=[sum(target(i+j)[0]<<i for i in range(d+1)) for j in range(2000)]
    _,sel=rank(cols);B=rows_from_cols([cols[j] for j in sel],d+1);K=inv(B)
    assert mm(B,K)==mm(K,B)==[1<<i for i in range(d+1)];certs+=1
print('PASS',factors,'actual dense-factor certificates;',fast,'binary-power genuine outputs;',certs,'two-sided inverse certificates')
