"""Actual raw CNF, Boolean NAND circuit and exact APX probability. Bitwords LSB first."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2537_C2544/R2537'),str(B/'recovered/C1130_exact_decision_wrapper')]
import native_prefix as R
from native_wrapper1130 import raw_verify

class Circuit:
    def __init__(self,n):
        self.n=n;self.nodes=[];self.cache={}
        self.inputs=tuple(range(n));self.zero=self.gate('const',0);self.one=self.gate('const',1)
    def gate(self,*k):
        if k not in self.cache:self.cache[k]=self.n+len(self.nodes);self.nodes.append(k)
        return self.cache[k]
    def nand(self,a,b):
        if a==self.zero or b==self.zero:return self.one
        if a==self.one and b==self.one:return self.zero
        return self.gate('nand',min(a,b),max(a,b))
    def inv(self,a):return self.nand(a,a)
    def and_(self,a,b):return self.inv(self.nand(a,b))
    def or_(self,a,b):return self.nand(self.inv(a),self.inv(b))
    def xor(self,a,b):
        t=self.nand(a,b);return self.nand(self.nand(a,t),self.nand(b,t))
    def mux(self,s,a,b):return self.or_(self.and_(s,a),self.and_(self.inv(s),b))
    def word(self,v,w):return tuple(self.one if v>>i&1 else self.zero for i in range(w))
    def add(self,a,b,c=None):
        assert len(a)==len(b)
        c=self.zero if c is None else c;z=[]
        for x,y in zip(a,b):
            u=self.xor(x,y);z.append(self.xor(u,c));c=self.or_(self.and_(x,y),self.and_(u,c))
        return tuple(z),c
    def sub(self,a,b):return self.add(a,tuple(self.inv(x) for x in b),self.one)
    def eq(self,a,b):
        t=self.one
        for x,y in zip(a,b):t=self.and_(t,self.inv(self.xor(x,y)))
        return t
    def rem(self,a,p,w):
        r=self.word(0,w)
        for bit in reversed(a):
            v=(bit,)+r;y,c=self.sub(v,self.word(p,w+1))
            r=tuple(self.mux(c,x,z) for x,z in zip(y,v))[:w]
        return r
    def modadd(self,a,b,p):
        v,c=self.add(a,b);return self.rem(v+(c,),p,len(a))
    def modneg(self,a,p):
        d,c=self.sub(self.word(p,len(a)),a);return self.rem(d,p,len(a))
    def modmul(self,a,b,p):
        w=len(a);ans=self.word(0,2*w)
        for i,x in enumerate(b):
            y=(self.zero,)*i+tuple(self.and_(x,z) for z in a)+(self.zero,)*(w-i)
            ans,_=self.add(ans,y)
        return self.rem(ans,p,w)
    def ev(self,poly,x,p):
        ans=self.word(0,len(x))
        for c in reversed(poly):ans=self.modadd(self.modmul(ans,x,p),c,p)
        return ans
    def eval(self,seed,out):
        assert len(seed)==self.n
        a=list(seed)
        for k in self.nodes:a.append(k[1] if k[0]=='const' else 1-(a[k[1]]&a[k[2]]))
        return a[out]
    def encode(self,out):
        # Concrete canonical field-list circuit code: input count, gate count,
        # op and args as self-delimiting binary integers, then output index.
        def num(n):
            x=bin(n+1)[2:];return '1'*len(x)+'0'+x
        return num(self.n)+num(len(self.nodes))+''.join(('0'+str(k[1])) if k[0]=='const' else ('1'+num(k[1])+num(k[2])) for k in self.nodes)+num(out)

def build(rows,order,p,slack,strategy):
    # raw parser returns signed literals, exact archived formula semantics.
    raw=R.raw([tuple((abs(l)-1,int(l>0)) for l in row) for row in rows]);rows=R.parse_raw(raw)
    assert sorted(set(abs(l) for row in rows for l in row))==sorted(order)
    D=max(sum(abs(l)==x for row in rows for l in row) for x in order)
    assert p>D and p>2**len(order)
    w=p.bit_length();b=w+slack;C=Circuit(b*len(order))
    zs=[C.rem(C.inputs[i*b:(i+1)*b],p,w) for i in range(len(order))]
    one=C.word(1,w);zero=C.word(0,w);claim=zero;ok=C.one
    for i,z in enumerate(zs):
        poly=strategy(C,i,zs[:i],p,w,D)
        assert len(poly)==D+1 and all(len(a)==w for a in poly)
        for a in poly:
            _,carry=C.sub(a,C.word(p,w));ok=C.and_(ok,C.inv(carry))
        ok=C.and_(ok,C.eq(C.modadd(C.ev(poly,zero,p),C.ev(poly,one,p),p),claim))
        claim=C.ev(poly,z,p)
    m=dict(zip(order,zs));f=one
    for row in rows:
        q=one
        for l in row:
            z=m[abs(l)]
            q=C.modmul(q,C.modadd(one,C.modneg(z,p),p) if l>0 else z,p)
        f=C.modmul(f,C.modadd(one,C.modneg(q,p),p),p)
    out=C.and_(ok,C.eq(claim,f))
    return C,out,raw,D

def exactP(C,out,delta):
    # Exact standard oracle value; exponential here on purpose, not FP.
    good=sum(C.eval(seed,out) for seed in product((0,1),repeat=C.n))
    q=Fraction(good,2**C.n)
    # Rational numerator/denominator binary code, length bound Def 2.3.
    assert q.numerator.bit_length()+q.denominator.bit_length()+4 <= len(C.encode(out))*delta**2
    return q

def constpoly(coefs):
    def strat(C,i,h,p,w,D):
        assert i==0
        return tuple(C.word(v%p,w) for v in (coefs+[0]*(D+1-len(coefs))))
    return strat

# Same native ordinary UNSAT formula, exact x(1-x) first polynomial.
rows=[(1,),(-1,)];p=17
for name,poly in [('honest',[0,1,-1]),('zero',[0,0,0]),('wrong',[0,2,-2])]:
    C,o,r,D=build(rows,[1],p,4,constpoly(poly))
    assert all(not raw_verify(r[:-1],(a,)) for a in (0,1))
    q=exactP(C,o,24)
    # Selected Boolean-only seeds (field 0,1) all pass even for zero prover.
    assert all(C.eval(tuple(v>>j&1 for j in range(C.n)),o) for v in (0,1))
    if name=='honest':assert q==1
    else:assert q<Fraction(1,6)
    print(name,'gates',len(C.nodes),'circuit bits',len(C.encode(o)),'seed bits',C.n,'P_exact',q,'Boolean-only acceptance=2/2')
# Literal UNSAT choice must remain fixed; same first polynomial check on SAT (x).
# #SAT=1, initial claim wrongly zero; honest scalar cannot pass consistency.
C,o,_,_=build([(1,)],[1],17,4,constpoly([0,1]))
assert exactP(C,o,24)==0
print('false zero-root on satisfiable native CNF rejects all seeds')

def decode_eval(code):
    i=0
    def bit():
        nonlocal i
        if i==len(code):raise ValueError('truncated')
        b=int(code[i]);i+=1;return b
    def num():
        t=0
        while bit():t+=1
        if t<1:raise ValueError('empty numeral')
        v=0
        for _ in range(t):v=2*v+bit()
        if v<2**(t-1):raise ValueError('noncanonical')
        return v-1
    n=num();ng=num();nodes=[]
    for j in range(ng):
        if bit():
            a,b=num(),num()
            if not (0<=a<=b<n+j):raise ValueError('bad wire')
            nodes.append(('nand',a,b))
        else:nodes.append(('const',bit()))
    o=num()
    if i!=len(code) or not 0<=o<n+ng:raise ValueError('bad ending')
    def run(seed):
        assert len(seed)==n
        a=list(seed)
        for k in nodes:a.append(k[1] if k[0]=='const' else 1-(a[k[1]]&a[k[2]]))
        return a[o]
    return n,run

# Two-round genuine adaptive strategy: after field challenge a, second
# message coefficient uses a(1-a), not merely its Boolean value.
def adaptive(C,i,h,p,w,D):
    zero=C.word(0,w);one=C.word(1,w)
    if i==0:return (zero,one,C.word(p-1,w))
    a=h[0];f=C.modmul(a,C.modadd(one,C.modneg(a,p),p),p)
    return (zero,f,zero)
C,o,r,_=build([(1,),(-1,),(2,)],[1,2],5,0,adaptive)
s=C.encode(o);n,run=decode_eval(s)
assert n==6 and all(run(seed)==C.eval(seed,o)==1 for seed in product((0,1),repeat=n))
for broken in (s[:-1],s+'0'):
    try:decode_eval(broken)
    except ValueError:pass
    else:raise AssertionError('invalid physical code')
assert all(not raw_verify(r[:-1],a) for a in product((0,1),repeat=2))
print('adaptive two round physical circuit',len(C.nodes),'gates',len(s),'bits',2**n,'exact bit seeds, 2 malformed rejected')
