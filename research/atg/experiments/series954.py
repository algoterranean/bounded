#!/usr/bin/env python3
"""Finite exact F2 coefficient, degree-2 approximant, rational mismatch and Hankel witness controls."""
import random
rng=random.Random(954)
def mul(a,b):
    c=0
    while b:
        i=(b&-b).bit_length()-1
        c^=a<<i;b&=b-1
    return c
def square(a):
    return mul(a,a)
def bits(a):
    while a:
        i=(a&-a).bit_length()-1
        yield i
        a&=a-1
def bit(a,n):return (a>>n)&1 if n>=0 and n<a.bit_length() else 0
def cap_pow(b,e,cap):
    p=1;b=min(b,cap)
    while e:
        if e&1:p=min(p*b,cap)
        e//=2
        if e:b=min(b*b,cap)
    return p
def s(n,base=10,ultra=False):
    q=base;p=1;e=j=1
    while True:
        B=2*(n+1)*q;K=B.bit_length()+1
        en=cap_pow(base,q,K) if ultra else min((j+1)*e,K)
        if en>=K:break
        qn=cap_pow(base,en,B+1)
        if qn>B:break
        p=p*(qn//q)+1;q=qn;e=en;j+=1
    return (n+1)*p//q-n*p//q
def t(n):return n.bit_count()&1
def tm_word(N):return sum(t(i)<<i for i in range(N))
def inter(n,base=10,ultra=False):return t(n//2) if n&1 else s(n//2,base,ultra)
def rat(n,p,q):return (n+1)*p//q-n*p//q
def build(p,q):
    U=sum(rat(i,p,q)<<i for i in range(q))
    D=1|(1<<(2*q));N=sum(1<<(2*i) for i in bits(U))
    a=mul(1|(1<<2),1|(1<<4));b=1|(1<<4);c=1<<2
    A2=mul(a,square(D))
    A1=mul(b,square(D))<<1
    A0=mul(a,square(N)) ^ (mul(b,mul(D,N))<<1) ^ (mul(c,square(D))<<2)
    assert A2 and max(A0.bit_length(),A1.bit_length(),A2.bit_length())<=4*q+7
    return (A0,A1,A2)
def coeff(P,n,seq):
    A0,A1,A2=P
    c=bit(A0,n)
    for i in bits(A1):
        if i<=n:c ^=seq(n-i)
    for i in bits(A2):
        if i<=n and (n-i)%2==0:c ^=seq((n-i)//2)
    return c
# independent full prefix multiplication vs specialized coeff
count=0;conv=0
for p,q,H in ((1,10,1),(11,100,2499)):
    G=build(p,q)
    N=2*H+2;A=sum(inter(i)<<i for i in range(N))
    # exact finite truncation using generic convolution of actual bit polynomials
    B=mul(G[2],mul(A,A)) ^ mul(G[1],A) ^ G[0]
    assert B&((1<<N)-1)==0
    for n in range(N):
        assert coeff(G,n,inter)==bit(B,n)==0
        count+=1
    conv+=N
# decimal ultra on binary indices; only use coefficients known by actual capped routine
G=build(1,10);binary=0
for n in [0,1,19,20,31,100,(1<<100)+1,(1<<1000)+3,(1<<10000)+5]:
    assert coeff(G,n,lambda m:inter(m,10,True))==0;binary+=1
# scaled ultra-Liouville base2 approximant q2=16; next denom exact bit length 65537
G=build(9,16)
for n in [0,1,31,100,(1<<100)+1,(1<<1000)+3,(1<<65000)+5]:
    assert coeff(G,n,lambda m:inter(m,2,True))==0;binary+=1
# exact Thue-Morse quadratic identity and quantitative rational mismatch
a=mul(1|2,1|4);b=1|4;c=2
for N in (30,200,1000):
    T=tm_word(N)
    assert (mul(a,mul(T,T))^mul(b,T)^c)&((1<<N)-1)==0
ratcount=0;linear=0
for d in range(1,26):
    for _ in range(40):
        P=rng.randrange(1<<(d+1));Q=(rng.randrange(1<<(d+1))|1)
        poly=mul(a,square(P))^mul(b,mul(P,Q))^mul(c,square(Q))
        assert poly and poly.bit_length()-1<=2*d+3
        R=0;qs=list(bits(Q))
        for n in range(2*d+4):
            v=bit(P,n)
            for j in qs:
                if 0<j<=n:v ^=bit(R,n-j)
            R |=v<<n
        assert R!=tm_word(2*d+4);ratcount+=1
        A0=rng.randrange(1<<(d+1));A1=rng.randrange(1<<(d+1));A0|=int(A0==A1==0)
        assert any(coeff((A0,A1,0),n,inter) for n in range(5*d+12));linear+=1
# actual full-rank minor certificates in guaranteed finite prefix
def select(cols):
    piv={};out=[]
    for i,x in enumerate(cols):
        y=x
        while y:
            r=y.bit_length()-1
            if r in piv:y^=piv[r]
            else:piv[r]=y;out.append(x);break
    return out
def mm(A,B):
    out=[]
    for row in A:
        z=0
        for i in bits(row):z^=B[i]
        out.append(z)
    return out
def inverse(A):
    d=len(A);mask=(1<<d)-1;H=[x|(1<<(d+i)) for i,x in enumerate(A)]
    for n in range(d):
        j=next(i for i in range(n,d) if bit(H[i],n))
        H[n],H[j]=H[j],H[n]
        for i in range(d):
            if i!=n and bit(H[i],n):H[i]^=H[n]
    assert [x&mask for x in H]==[1<<i for i in range(d)]
    return [x>>d for x in H]
ranks=0
for d in range(1,61):
    cols=[sum(inter(i+j)<<i for i in range(d+1)) for j in range(4*d+8)]
    sel=select(cols);assert len(sel)==d+1
    B=[sum(bit(x,i)<<j for j,x in enumerate(sel)) for i in range(d+1)]
    K=inverse(B);assert mm(B,K)==mm(K,B)==[1<<i for i in range(d+1)]
    ranks+=1
print('PASS',count,'literal quadratic horizon coefficients;',conv,'generic truncation checks;',binary,'binary Frobenius coefficients;',ratcount,'rational Thue-Morse mismatch polynomials;',linear,'linear interleaved relation failures;',ranks,'actual invertible bounded Hankel minors')
