"""Actual reply-code ring expressions, exact odd denominator bit compiler."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2649_C2656'/'D2650')]
from affine_compiler import *
from dataclasses import dataclass

@dataclass
class Expr:
    terms:list # signed coefficient, nonnegative binary shift
    den:int
    def numerator(self):return sum(c<<s for c,s in self.terms)
    def value(self):
        n=self.numerator();assert self.den>0 and n>=0 and n%self.den==0
        return n//self.den
    def add(self,other):
        return Expr([(c*other.den,s) for c,s in self.terms]+[(c*self.den,s) for c,s in other.terms],self.den*other.den)
    def mul(self,other):
        return Expr([(a*b,s+t) for a,s in self.terms for b,t in other.terms],self.den*other.den)

def short(v):
    assert v>=0
    return Expr([(v,0)],1)

def unary(v):
    assert v>=0
    return Expr([(1,v),(-1,0)],1)

def msp_expr(e,s):
    assert s>=0
    terms=[]
    for lo,hi in normalized_runs(e.terms):
        if hi>s:
            terms.extend([(1,hi-s),(-1,max(0,lo-s))])
    # N' = floor(N/2^s). Quotient truncation by D gives actual msp.
    r=sum((c*pow(2,j,e.den)) % e.den for c,j in terms)%e.den
    terms.append((-r,0))
    result=Expr(terms,e.den)
    assert result.value()==e.value()>>s
    return result

def len_expr(e):return short(e.value().bit_length())

def smash_expr(a,b):return Expr([(1,a.value().bit_length()*b.value().bit_length())],1)

def reply_expr(N,G,code,irregular):
    w=(N+G).bit_length();B=1<<w;R=B*B;D=(R-1)**2
    L=G-irregular;u=N+irregular-1;t=2*w*irregular
    low=code&((1<<t)-1)
    # (1-R)^2 sum_{j<L}(u+j)R^j =
    # u+(1-u)R-(u+L)R^L+(u+L-1)R^(L+1).
    terms=[(D*low,0),((1+B)*u,t),((1+B)*(1-u),t+2*w),
           (-(1+B)*(u+L),t+2*w*L),((1+B)*(u+L-1),t+2*w*(L+1))]
    e=Expr(terms,D);assert e.value()==code
    return e

def one_runs(x):
    assert x>=0
    result=[];j=0
    while x:
        z=(x&-x).bit_length()-1
        x>>=z;j+=z
        # number of low ones
        t=((x+1)&-(x+1)).bit_length()-1
        result.append((j,j+t));x>>=t;j+=t
    return result

def support_events(terms):
    events={}
    for coeff,s in terms:
        sign=1 if coeff>=0 else -1
        v=abs(coeff)
        while v:
            i=(v&-v).bit_length()-1
            events[s+i]=events.get(s+i,0)+sign
            v&=v-1
    return sorted((p,z) for p,z in events.items() if z)

def normalized_runs(terms):
    """Sparse signed bit carry, gap fast-forward after c in {0,-1}."""
    carry=0;j=0;runs=[]
    def emit(lo,hi):
        if lo==hi:return
        if runs and runs[-1][1]==lo:runs[-1]=(runs[-1][0],hi)
        else:runs.append((lo,hi))
    def gap(t):
        nonlocal j,carry
        while j<t and carry not in (0,-1):
            carry,b=divmod(carry,2)
            if b:emit(j,j+1)
            j+=1
        if carry==-1:emit(j,t)
        j=t
    for p,v in support_events(terms):
        gap(p)
        carry,b=divmod(carry+v,2)
        if b:emit(j,j+1)
        j+=1
    assert carry>=0 # nonnegative numerator
    while carry:
        carry,b=divmod(carry,2)
        if b:emit(j,j+1)
        j+=1
    return runs

def vec_mul(d,A,B,z):
    w=len(A)+len(B);out=[z]*w
    for j,b in enumerate(B):
        row=[z]*j+[d.band(a,b) for a in A]+[z]*(w-j-len(A))
        out,_=addVec(d,out,row,z)
    return out

def mul_const(d,A,c,width,z):
    out=[z]*width
    while c:
        j=(c&-c).bit_length()-1
        row=([z]*j+A+[z]*width)[:width]
        out,_=addVec(d,out,row,z)
        c&=c-1
    return out

def modvec(d,A,m,z,o):
    _,rem=divConst(d,A,m,z,o)
    return rem[:m.bit_length()]

def constant_vec(v,width,z,o):
    return [o if v>>k&1 else z for k in range(width)]

def prefix_intervals(runs,M,D):
    points=sorted({0,M,*[min(M,x) for pair in runs for x in pair]})
    intervals=[]
    for l,h in zip(points,points[1:]):
        if l==h:continue
        C=0;e=0
        for a,b in runs:
            if l<a:C+=pow(2,b,D)-pow(2,a,D)
            elif l<b:C+=pow(2,b,D);e=1
        intervals.append((l,h,C%D,e))
    return intervals

def quotient_table(N,ell,expr):
    assert N>=ell
    M=1<<ell;D=expr.den;Y=expr.value();assert D%2==1 and Y.bit_length()<=M
    runs=normalized_runs(expr.terms)
    assert runs==one_runs(expr.numerator())
    d=DAG(N);z,o=const_pair(d);addr=list(range(ell))
    if D==1:
        out=z
        for a,b in runs:out=d.bor(out,interval(d,ell,a,b,z,o))
        return d,d.band(out,o),runs
    w=D.bit_length();C=[z]*w;e=z
    for l,h,v,b in prefix_intervals(runs,M,D):
        if v==0 and b==0:continue
        g=interval(d,ell,l,h,z,o)
        for i in range(w):
            if v>>i&1:C[i]=d.bor(C[i],g)
        if b:e=d.bor(e,g)
    # Inverse 2^j mod D, for all j encoded by ell address bits.
    inv=pow(2,-1,D);p=constant_vec(1,w,z,o)
    for bit in addr:
        prod=mul_const(d,p,inv,2*w,z)
        r=modvec(d,prod,D,z,o)
        p=[choose(d,bit,b,a) for a,b in zip(p,r)]
        inv=(inv*inv)%D
    r=modvec(d,vec_mul(d,p,C,z),D,z,o)
    # If e=1, subtract 1 modulo odd D. If r is odd parity flips
    # except at r=0, where D−1 is even. Hence quotient low bit is
    # r0 except the case e=1,r=0 (then quotient low bit=1).
    iszero=o
    for bit in r:iszero=d.band(iszero,d.neg(bit))
    result=d.bor(r[0],d.band(e,iszero))
    return d,d.band(result,o),runs
