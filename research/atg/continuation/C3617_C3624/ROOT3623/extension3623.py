"""Exact paid finite-extension sparse NS/PCR packets for the unchanged old tensor rank equations.
Every byte represents a physical bit (0/1). No domain enlargement or compact exponents.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3145_C3152'/'G3148'))
import ns3148 as old

def modpoly(a,h):
    d=h.bit_length()-1
    if d<0: raise ValueError
    while a and a.bit_length()>d:
        a^=h<<(a.bit_length()-h.bit_length())
    return a

def mul(a,b,h):
    d=h.bit_length()-1
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a>>d:a^=h
    return z

def gcd(a,b):
    while b:a,b=b,modpoly(a,b)
    return a

def irreducible(h,e):
    # Monic degree e, h divides X^(2^e)-X, and no irreducible factor
    # of degree <= floor(e/2). For any reducible polynomial such a factor exists.
    if e<1 or h.bit_length()!=e+1:return False
    x=modpoly(2,h); y=x
    for j in range(1,e+1):
        y=mul(y,y,h)
        if j<=e//2 and gcd(y^x,h)!=1:return False
    return y==x

class Reader:
    def __init__(self,packet):
        if not isinstance(packet,(bytes,bytearray,tuple,list)) or not packet or packet[-1]!=1 or any(b not in (0,1) for b in packet):raise ValueError
        self.p=packet; self.end=len(packet)-1; self.j=0
    def bits(self,n):
        if n<0 or n>self.end-self.j:raise ValueError
        v=0
        for b in self.p[self.j:self.j+n]:v=2*v+b
        self.j+=n;return v
    def nat(self):
        n=0
        while self.j<self.end and self.p[self.j]==0:self.j+=1;n+=1
        return self.bits(n+1)-1
    def count(self):
        v=self.nat()
        if v<0 or v>self.end-self.j:raise ValueError
        return v
    def field(self):
        e=self.count()
        if e<1:raise ValueError
        h=(1<<e)|self.bits(e)
        if not irreducible(h,e):raise ValueError
        return e,h
    def sparse(self,n,e):
        p={};prev=None
        for _ in range(self.count()):
            a=self.bits(e)
            m=tuple(self.nat() for _ in range(self.count()))
            if a==0 or any(i>=n for i in m) or tuple(sorted(m))!=m or (prev is not None and prev>=m):raise ValueError
            p[m]=a;prev=m
        return p
    def done(self):return self.j==self.end

def field_bits(e,h):
    assert irreducible(h,e)
    return list(old.gamma(e))+[(h>>j)&1 for j in range(e-1,-1,-1)]
def fixedbits(a,e):
    assert 0<=a<1<<e
    return tuple((a>>j)&1 for j in range(e-1,-1,-1))
def sparse_bits(p,n,e):
    out=list(old.gamma(len(p)))
    for m,a in sorted(p.items()):
        assert a>0 and tuple(sorted(m))==m and all(0<=j<n for j in m)
        out+=fixedbits(a,e)+old.gamma(len(m))
        for j in m:out+=old.gamma(j)
    return out

def axioms(T,d,paid_k,pcr):
    if not paid_k or any(b!=1 for b in paid_k):raise ValueError
    # old.eqpoly checks dense shape before building equations, k is physically paid.
    n,eq=old.eqpoly(T,d,len(paid_k)-1)
    if pcr:
        eq += [((j+n,j+n),(j+n,)) for j in range(n)]
        eq += [((j,),(j+n,),()) for j in range(n)]
    return n*(2 if pcr else 1),[{m:1 for m in p} for p in eq]

def add_to(p,m,a):
    v=p.get(m,0)^a
    if v:p[m]=v
    elif m in p:del p[m]

def lin(p,q,a,b,h):
    r={}
    for c,v in ((a,p),(b,q)):
        for m,w in v.items():add_to(r,m,mul(c,w,h))
    return r

def shift(p,x):
    return {tuple(sorted(m+(x,))):a for m,a in p.items()}

def encode_ns(coeffs,n,e,h):
    out=field_bits(e,h)+list(old.gamma(len(coeffs)))
    for p in coeffs:out+=sparse_bits(p,n,e)
    return bytes(out+[1])

def parse_ns(packet,n,m):
    r=Reader(packet);e,h=r.field()
    if r.count()!=m:raise ValueError
    coeff=[r.sparse(n,e) for _ in range(m)]
    if not r.done():raise ValueError
    return e,h,coeff

def verify_ns(T,d,paid_k,packet):
    try:
        n,A=axioms(T,d,paid_k,False)
        e,h,coeff=parse_ns(packet,n,len(A))
        result={}
        # The input generators are over F2, so every nonzero generator
        # coefficient is 1; extension multiplication is not needed here.
        for g,p in zip(coeff,A):
            for a,u in g.items():
                for b in p:add_to(result,tuple(sorted(a+b)),u)
        return result=={():1}
    except (ValueError,TypeError,IndexError,OverflowError):return False

def encode_pcr(lines,n,e,h):
    out=field_bits(e,h)+list(old.gamma(len(lines)))
    for op,args,p in lines:
        out+=fixedbits(op,2)
        if op==0:out+=old.gamma(args[0])
        elif op==1:out+=old.gamma(args[0])+old.gamma(args[1])
        elif op==2:
            i,j,a,b=args
            out+=old.gamma(i)+old.gamma(j)+fixedbits(a,e)+fixedbits(b,e)
        else:raise ValueError
        out+=sparse_bits(p,n,e)
    return bytes(out+[1])

def parse_pcr(packet,n):
    r=Reader(packet);e,h=r.field();m=r.count();lines=[]
    for _ in range(m):
        op=r.bits(2)
        if op==0:args=(r.nat(),)
        elif op==1:args=(r.nat(),r.nat())
        elif op==2:args=(r.nat(),r.nat(),r.bits(e),r.bits(e))
        else:raise ValueError
        lines.append((op,args,r.sparse(n,e)))
    if not r.done():raise ValueError
    return e,h,lines

def validate_pcr(A,n,h,lines):
    db=[]
    try:
        for op,args,p in lines:
            if op==0:
                (j,)=args
                if not 0<=j<len(A):return False
                q=A[j]
            elif op==1:
                j,x=args
                if not 0<=j<len(db) or not 0<=x<n:return False
                q=shift(db[j],x)
            elif op==2:
                j,k,a,b=args
                if not 0<=j<len(db) or not 0<=k<len(db):return False
                q=lin(db[j],db[k],a,b,h)
            else:return False
            if q!=p:return False
            db.append(p)
        return bool(db) and db[-1]=={():1}
    except (ValueError,TypeError,IndexError):return False

def verify_pcr(T,d,paid_k,packet):
    try:
        n,A=axioms(T,d,paid_k,True)
        e,h,lines=parse_pcr(packet,n)
        return validate_pcr(A,n,h,lines)
    except (ValueError,TypeError,IndexError,OverflowError):return False

def descend_ns(T,d,paid_k,packet):
    # Standard polynomial basis contains 1; first coordinate is the constant bit.
    if not verify_ns(T,d,paid_k,packet):raise ValueError
    n,A=axioms(T,d,paid_k,False)
    e,h,coeff=parse_ns(packet,n,len(A))
    result=old.encode([{m for m,a in p.items() if a&1} for p in coeff],n)
    assert old.verify_paid(T,d,paid_k,result)
    return result

def descend_pcr(T,d,paid_k,packet):
    # Direct paid field-basis simulation. e is physically paid by the modulus
    # and coefficient word, so polynomial in e and proof length is polynomial
    # in the original bit packet. ROOT3615 additionally proves the dimension-free
    # abstract size simulation using the finite span of actual coefficients.
    if not verify_pcr(T,d,paid_k,packet):raise ValueError
    n,A=axioms(T,d,paid_k,True)
    e,h,lines=parse_pcr(packet,n)
    base=[];refs=[]
    def put(op,args,p):
        base.append((op,args,p));return len(base)-1
    # Use an axiom actually present, not an arbitrary unused input axiom.
    # Thus even the auxiliary zero line introduces no new distinct monomial.
    op,args,p=lines[0];assert op==0
    a0=put(0,args,p);zero=put(2,(a0,a0,0,0),{})
    for op,args,p in lines:
        line=[]
        for r in range(e):
            if op==0:
                j,=args
                idx=put(0,(j,),A[j]) if r==0 else zero
            elif op==1:
                j,x=args;src=refs[j][r]
                idx=put(1,(src,x),shift(base[src][2],x))
            else:
                j,k,a,b=args;idx=zero
                for c,src in ((a,j),(b,k)):
                    for i in range(e):
                        if mul(c,1<<i,h)>>r&1:
                            q=refs[src][i]
                            idx=put(2,(idx,q,1,1),lin(base[idx][2],base[q][2],1,1,3))
            assert base[idx][2]=={m:1 for m,a in p.items() if a>>r&1}
            line.append(idx)
        refs.append(line)
    # Retain the first coordinate of the actual final line as terminal.
    i=refs[-1][0]
    base=base[:i+1]
    original_support={m for _,_,p in lines for m in p}
    assert all(set(p)<=original_support for _,_,p in base)
    result=encode_pcr(base,n,1,3)
    assert verify_pcr(T,d,paid_k,result)
    return result
