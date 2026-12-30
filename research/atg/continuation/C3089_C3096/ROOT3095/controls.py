"""Actual variable-prime binary digit gates and compressed exponent monomial source."""
from pathlib import Path
from itertools import product
from math import isqrt
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def isprime(p):return p>=2 and all(p%j for j in range(2,isqrt(p)+1))
def bits(x,n):return [(x>>j)&1 for j in range(n)]
def digits(x,p,n):
    s=[]
    for _ in range(n):s.append(x%p);x//=p
    assert x==0
    return s

def vp(x,p):
    assert x>0
    a=0
    while x%p==0:x//=p;a+=1
    return a

def build(p,w,loss,tag):
    # Binary gates for a variable-radix digit adder. No p^2 truth table.
    assert isprime(p) and 0<=loss<=w and w>0
    b=(p-1).bit_length();k=len(tag);F=[[(i,bool(x))] for i,x in enumerate(tag)];gates=[];nv=k
    def alloc(n):
        nonlocal nv
        s=list(range(nv,nv+n));nv+=n;return s
    def gate(a,b,f):
        c=alloc(1)[0];gates.append((a,b,c,f))
        for x,y in product((0,1),repeat=2):F.append([(a,not x),(b,not y),(c,bool(f(x,y)))])
        return c
    def equal(a,b):F.extend([[(a,False),(b,True)],[(a,True),(b,False)]])
    # Public p comparison via forbidden binary words (O(p), poly in unary m).
    # For fully general compact p huge, use an O(log p) comparator instead.
    def range_guard(W):
        for d in range(p,1<<b):F.append([(v,not bool(x)) for v,x in zip(W,bits(d,b))])
    X=[alloc(b) for _ in range(w)];E=[alloc(b) for _ in range(w)];C=alloc(w+1)
    F.append([(C[0],False)])
    for i in range(w):
        range_guard(X[i]);range_guard(E[i])
        if i<w-loss:F.extend([[(j,False)] for j in E[i]])
        carry=C[i]
        for j in range(b):
            a=X[i][j];e=E[i][j];z=gate(a,e,lambda x,y:x^y)
            y=gate(z,carry,lambda x,y:x^y)
            if p>>j&1:equal(y,C[i+1])
            else:F.append([(y,False)])
            z1=gate(a,e,lambda x,y:x&y);z2=gate(z,carry,lambda x,y:x&y)
            carry=gate(z1,z2,lambda x,y:x|y)
        if p>>b&1:equal(carry,C[i+1])
        else:F.append([(carry,False)])
    raw=N.encode_formula(F)
    def assign(x,e):
        out=list(tag)+[0]*(nv-k);aa=digits(x,p,w);bb=digits(e,p,w);cin=0
        for i,(a,b0) in enumerate(zip(aa,bb)):
            for v,x0 in zip(X[i],bits(a,b)):out[v]=x0
            for v,x0 in zip(E[i],bits(b0,b)):out[v]=x0
            out[C[i]]=cin;cin=(a+b0+cin)//p
        out[C[-1]]=cin
        for a,c,v,f in gates:out[v]=f(out[a],out[c])
        return out
    return raw,assign

def descriptor(m,z):
    M=m+2;ps=[p for p in range(2,M+1) if isprime(p)];assert len(ps)>=2
    s=sum(z.trace);w=sum((i+1)*b for i,b in enumerate(z.trace));clock=sum(z.clock)
    pi=(z.q+len(z.trace)+int(z.yes))%len(ps);p=ps[pi]
    ell=ps[(pi+1+w%(len(ps)-1))%len(ps)];assert ell!=p
    U=1+(w+z.q)%(M*M);V=1+(clock+len(z.clock)+sum(z.assignment))%(M*M)
    D=1<<(M-2);a=(D+w%D,2*D+(s+z.q)%D);b=(D+(clock+z.q)%D,(clock+len(z.trace))%D)
    assert all(x.bit_length()<=M for x in a+b)
    return p,ell,U,V,a,b

def normalized(p,ell,U,V,a,b,Q):
    c=min(vp(U,p)+a[0],vp(V,p)+b[0]);mod=p**Q
    def term(W,e):
        f=vp(W,p);r=f+e[0]-c;assert r>=0
        if r>=Q:return 0
        return (W//p**f)*pow(p,r,mod)*pow(ell,e[1],mod)%mod
    return (term(U,a)-term(V,b))%mod,c

def source(m,z):
    M=m+2;p,ell,U,V,a,b=descriptor(m,z);t=m+1
    R=t*(m-1)**3;L=t//2;Qbits=R+L;tag=[1];k=max(M,(M*M).bit_length())
    for v in (p,ell,U,V,*a,*b):tag.extend(bits(v,k))
    F,assign=build(p,Qbits,L,tag);y,c=normalized(p,ell,U,V,a,b,Qbits);mod=p**Qbits
    x=pow(y,t,mod);e=(-x)%mod
    # Tiny test only: expanded residue independent check.
    X=U*p**a[0]*ell**a[1]-V*p**b[0]*ell**b[1]
    assert X%p**c==0 and (X//p**c)%mod==y
    expected=X==0 or t*vp(abs(X//p**c),p)>=R
    return F,assign(x,e),assign(0,0),expected,(p,ell,U,V,a,b,c,R,L,e)

def make_code(q,sign):return N.serialize([N.Row(q if sign else q+1,(0,)*5+(1,)*6)]*(N.SCAN_D*q),q,5)
def packet(E,dec,F,m,w,sign):
    q,tab=dec;machine=N.Machine(F,5,q,lambda s,a,v:tab[N.scan_index(s,a,v)])
    rows=[Q.snap(machine)];machine.step();rows.append(Q.snap(machine))
    return Q.build(E,F,rows,m,w if sign else None)
first=N.encode_formula([[(0,True)]])
qtests=vtests=cross=0;maxraw=0;hits=[];nonzero=[];places=[];seen=[]
for m in range(1,4):
    rr=[]
    for q,sign in ((1,True),(2,False),(3,True)):
        E=make_code(q,sign);dec=N.parse(E,5);z1=packet(E,dec,first,m,[1],sign)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z1,dec);qtests+=1
        F,W,good,expected,data=source(m,z1);maxraw=max(maxraw,len(F));places.append(data[0]);seen.append((m,q,data[:7]))
        assert N.raw_verify(F,W)==expected;assert N.raw_verify(F,good);vtests+=2
        bad=W[:];bad[-1]^=1;assert not N.raw_verify(F,bad);vtests+=1
        if expected:
            hits.append((m,q))
            if data[-1]:nonzero.append((m,q))
        z2=packet(E,dec,F,m,good,sign)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(W),z2,dec)==(sign or not expected);qtests+=1
        rr.append((F,W,data,expected))
    for i,j in product(range(len(rr)),repeat=2):
        F,W,data,ok=rr[i];other=rr[j]
        assert N.raw_verify(F,other[1])==(data[:6]==other[2][:6] and other[3]);cross+=1
        assert not N.raw_verify(first,other[1]);assert not N.raw_verify(F,[0]);cross+=2
print('actual variable-prime radix Q',qtests,'Val',vtests,'cross-tag/round',cross,'places',sorted(set(places)),'max raw bits',maxraw,'hits',hits,'nonzero errors',nonzero)
print('adaptive descriptors',seen)
# Independent modular normalization for growing primes without expanded powers.
checks=0
for m in range(4,65):
    M=m+2;ps=[p for p in range(2,M+1) if isprime(p)];p=ps[-1];ell=ps[-2];j=1<<m
    U=p*2;V=p*3;ex=(j+4,j+1);ey=(j+1,2*j+1);Qbits=m+7
    w,c=normalized(p,ell,U,V,ex,ey,Qbits)
    # Both coefficients have p valuation 1 (p>=5 here).
    mod=p**Qbits;expected=(2*pow(p,3,mod)*pow(ell,j+1,mod)-3*pow(ell,2*j+1,mod))%mod
    assert c==j+2 and w==expected;checks+=1
print('compressed growing-prime local residues',checks,'max prime',p,'last exponent bits',j.bit_length(),'retained modulus digits',Qbits)
