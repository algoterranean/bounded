"""Literal historical raw exact-one CNF; weighted zero attack with public vectors.
Fields tiny for reproducible controls, not cryptographic security tests."""
from pathlib import Path
from itertools import product, combinations
from random import Random
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
rng=Random(2622)
RED={2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011,8:0x11b}

class Field:
    def __init__(self,l): self.l=l;self.q=1<<l;self.red=RED[l]
    def mul(self,a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&self.q:a^=self.red
        return c
    def pow(self,a,n):
        b=1
        while n:
            if n&1:b=self.mul(b,a)
            a=self.mul(a,a);n>>=1
        return b
    def div(self,a,b):
        assert b
        return self.mul(a,self.pow(b,self.q-2))
    def prod(self,x):
        a=1
        for b in x:a=self.mul(a,b)
        return a
    def eval(self,g,x):
        a=0
        for c in reversed(g):a=self.mul(a,x)^c
        return a
    def interp(self,ys):
        # Distinct interpolation points 0,1,... represented as GF elements.
        # Subtraction equals addition in characteristic two.
        n=len(ys);assert n<=self.q
        out=[0]*n
        for i,y in enumerate(ys):
            p=[1];den=1
            for j in range(n):
                if j==i:continue
                a=[0]*(len(p)+1)
                for k,c in enumerate(p):
                    a[k]^=self.mul(c,j);a[k+1]^=c
                p=a;den=self.mul(den,i^j)
            coeff=self.div(y,den)
            for k,c in enumerate(p):out[k]^=self.mul(coeff,c)
        assert [self.eval(out,x) for x in range(n)]==ys
        return out

def mask(weights,l):
    # Each column concatenates t public field representations.
    n=len(weights[0]);basis={}
    for j in range(n):
        a=sum(z[j]<<(l*k) for k,z in enumerate(weights));b=1<<j
        while a:
            i=a.bit_length()-1
            if i not in basis:
                basis[i]=(a,b);break
            c,d=basis[i];a^=c;b^=d
        if a==0:
            assert b
            return tuple(i for i in range(n) if b>>i&1)
    raise AssertionError("dimension bound")

def formula(n,S):
    # Include all actual variables (pair exclusions), require one in S,
    # disallow every outside S by explicit unit.
    return [[(i,1) for i in S]] + [[(i,0),(j,0)] for i,j in combinations(range(n),2)] + [[(i,0)] for i in range(n) if i not in S]

def rawpoly(K,F,x,z):
    def fals(i,s):return (1^x[i]) if s else x[i]
    a=K.prod(1^K.prod(fals(i,s) for i,s in cl) for cl in F)
    return K.mul(a,K.prod((1^u)^K.mul(u,w) for u,w in zip(x,z)))

def partial(K,F,n,z,pre,x):
    l=n-len(pre)-1
    ys=[0]*l
    v=rawpoly(K,F,pre+[x]+ys,z)
    for j in range(l):
        ys[j]=1;v^=rawpoly(K,F,pre+[x]+ys,z);ys[j]=0
    return v

def honest(K,F,n,z):
    # deg_i <= n+1: n−1 pair clauses, at most one positive or
    # negative unit clause, and one weight factor.
    d=n+1;assert d+1<=K.q
    pre=[];alleged=0;transcript=[]
    for i in range(n):
        ys=[partial(K,F,n,z,pre,x) for x in range(d+1)]
        g=K.interp(ys)
        assert g[0]^K.eval(g,1)==alleged
        # Challenge revealed after g: actual verifier random field point.
        r=rng.randrange(K.q)
        alleged=K.eval(g,r);transcript.append((g,r));pre.append(r)
        assert alleged==partial(K,F,n,z,pre[:-1],r)
    assert alleged==rawpoly(K,F,pre,z)
    # independently replay the message consistency; no source truth oracle.
    v=0;rs=[]
    for g,r in transcript:
        assert len(g)==d+1 and K.eval(g,0)^K.eval(g,1)==v
        v=K.eval(g,r);rs.append(r)
    assert v==rawpoly(K,F,rs,z)
    return transcript

native=cases=weighted=receipts=rounds=rawbits=0
for l,t in [(2,1),(3,1),(4,1),(4,2),(5,2),(6,2),(8,1)]:
    K=Field(l);n=t*l+1
    for a in range(1,K.q):assert K.mul(a,K.div(1,a))==1
    for rep in range(12):
        zz=[[rng.randrange(K.q) for _ in range(n)] for _ in range(t)]
        S=mask(zz,l);selected=set(S)
        F=formula(n,S);f=Q.mark(Q.N.encode_formula(F));rawbits+=len(f)
        # Guaranteed positive witness in the historical actual representation.
        for j in range(n):
            a=[int(i==j) for i in range(n)]
            assert bool(Q.val(f,Q.mark(a)))==(j in selected);native+=1
        # Exhaustive native support count for smaller actual CNF instances.
        if n<=9:
            for a in product((0,1),repeat=n):
                valid=sum(a)==1 and any(a[j] for j in S)
                assert bool(Q.val(f,Q.mark(a)))==valid;native+=1
        else:
            for _ in range(40):
                a=[rng.randrange(2) for _ in range(n)]
                valid=sum(a)==1 and any(a[j] for j in S)
                assert bool(Q.val(f,Q.mark(a)))==valid;native+=1
        for z in zz:
            v=0
            for j in S:v^=z[j]
            assert v==0;weighted+=1
            # Verify partial suffix shortcut against literal actual raw
            # polynomial on random prefix/challenge points for small n.
            if n<=9:
                i=rng.randrange(n);pre=[rng.randrange(K.q) for _ in range(i)]
                x=rng.randrange(K.q);total=0
                for tail in product((0,1),repeat=n-i-1):
                    total^=rawpoly(K,F,pre+[x]+list(tail),z)
                assert total==partial(K,F,n,z,pre,x)
            # GF(4) too small for n+2 points? n=3,d=4, skip interpolation;
            # all other chosen parameters fit field degree.
            if n+2<=K.q and rep<3:
                tr=honest(K,F,n,z);receipts+=1;rounds+=len(tr)
        cases+=1
print("public-weight dependent masks",cases,"native marked Val checks",native,
      "simultaneous zero claims",weighted,"raw marked bits",rawbits)
print("actual honest raw weighted sumcheck receipts",receipts,"accepted rounds",rounds)
# Independent ideal-vs-public hash finite controls: fixed source before field vector
# sampled, nonzero witness polynomial verified on all field points for n=2.
roots=total=0
K=Field(3)
for F,CN in [([(0,1)],[[ (0,1)],[(1,0)]]), ([],[[(0,1),(1,1)]])]:
    f=Q.mark(Q.N.encode_formula(CN));W=[a for a in product((0,1),repeat=2) if Q.val(f,Q.mark(a))]
    assert W
    hit=0
    for z in product(range(K.q),repeat=2):
        v=0
        for a in W:v^=K.prod(z[j] if a[j] else 1 for j in range(2))
        hit+=v==0;total+=1
    assert hit<=2*K.q;roots+=hit
print("fixed native source weighted root controls",total,"zeros",roots)
