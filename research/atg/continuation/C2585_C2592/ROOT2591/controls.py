"""Finite explicit marked SAT subpacks and Fourier/field controls."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from random import Random
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
rng=Random(2591)
def enc(F):return bytes(Q.mark(N.encode_formula(F)))
def val(F,w):return Q.val(enc(F),bytes(Q.mark(w)))
bad=(((0,1),),((0,0),))
badword=enc(bad)
assert all(not val(bad,(x,)) for x in (0,1))
def fwht(a):
    a=list(a);h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):
                x,y=a[j],a[j+h];a[j],a[j+h]=x+y,x-y
        h*=2
    return a
def rank(rows):
    rows=list(rows);r=0
    for j in range(len(rows)):
        k=next((i for i in range(r,len(rows)) if rows[i]>>j&1),None)
        if k is None:continue
        rows[r],rows[k]=rows[k],rows[r]
        for i in range(len(rows)):
            if i!=r and rows[i]>>j&1:rows[i]^=rows[r]
        r+=1
    return r
def qval(x,pairs,linear):
    return (sum(x[i]*x[j] for i,j in pairs)+sum(x[i] for i in linear))%2
def xor_cl(a,b,c):
    return [((a,1-u),(b,1-v),(c,1-w)) for u,v,w in product((0,1),repeat=3) if w!=(u^v)]
def and_cl(a,b,c):
    return [((a,1-u),(b,1-v),(c,1-w)) for u,v,w in product((0,1),repeat=3) if w!=(u&v)]
def make(n,x,pairs,linear,target,ors,affine):
    W=list(x)
    F=[((i,0),(i,1)) for i in range(n)]
    terms=list(linear)
    for i,j in pairs:
        v=len(W); W.append(x[i]&x[j]); F+=and_cl(i,j,v); terms.append(v)
    # XOR accumulator canonical zero start, fixed output parity unit.
    a=len(W); W.append(0); F.append(((a,0),))
    for v in terms:
        b=len(W);W.append(W[a]^W[v]); F+=xor_cl(a,v,b);a=b
    F.append(((a,target),))
    for mask,b0 in affine:
        a=len(W);W.append(0);F.append(((a,0),))
        for i in range(n):
            if (mask>>i)&1:
                b=len(W);W.append(W[a]^W[i]);F+=xor_cl(a,i,b);a=b
        F.append(((a,b0),))
    F+=list(ors)
    return tuple(F),tuple(W)
def gf_mul(a,b,poly,s):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>s:a^=poly
    return r
def gf_mod(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def irreducible(s):
    for p in range((1<<s)+1,1<<(s+1),2):
        if all(gf_mod(p,d)!=0 for t in range(1,s//2+1) for d in range(1<<t,1<<(t+1))):return p
    raise ValueError(s)
def trace(a,p,s):
    tr=a
    for _ in range(s-1):
        a=gf_mul(a,a,p,s);tr^=a
    assert tr in (0,1)
    return tr
def tape(a,b,B,p,s):
    vals=[];power=1
    for _ in range(B):
        vals.append(trace(gf_mul(b,power,p,s),p,s));power=gf_mul(power,a,p,s)
    return sum(v<<i for i,v in enumerate(vals))

phase_checks=raw_checks=norm_checks=hit_checks=root_checks=0
for n in range(3,7):
    xs=[tuple((v>>i)&1 for i in range(n)) for v in range(1<<n)]
    for trial in range(12):
        pairs=[p for p in combinations(range(n),2) if rng.randrange(3)==0]
        linear=[i for i in range(n) if rng.randrange(4)==0]
        rows=[sum(1<<j for i,j in pairs if i==k)+sum(1<<i for i,j in pairs if j==k) for k in range(n)]
        r=rank(rows);assert r%2==0
        phase=fwht([(-1)**qval(x,pairs,linear) for x in xs])
        assert sum(abs(v) for v in phase)==(1<<n)*(1<<(r//2))
        assert sum(v!=0 for v in phase)==1<<r
        phase_checks+=1
        # Choose one reference x to ensure the accepted set is nonempty.
        ref=rng.choice(xs);target=qval(ref,pairs,linear)
        affine=[(rng.randrange(1,1<<n),0)] if trial%3==0 else []
        affine=[(mask,sum(ref[i] for i in range(n) if mask>>i&1)%2) for mask,b in affine]
        # Select OR clauses containing a chosen true literal at ref.
        ors=[]
        for _ in range(trial%3):
            i=rng.randrange(n);j=rng.randrange(n)
            ors.append(((i,ref[i]),(j,rng.randrange(2))))
        table=[]
        f0=None
        for x in xs:
            F,W=make(n,x,pairs,linear,target,ors,affine)
            if f0 is None:f0=F
            assert F==f0
            # Actual two-row subpack: first marked witness, second
            # fixed negative singleton, literal receipt from actual residual.
            hit=val(F,W) and enc(bad)==badword
            want=(qval(x,pairs,linear)==target and
                  all(sum(x[i] for i in range(n) if mask>>i&1)%2==b for mask,b in affine) and
                  all(any(x[i]==b for i,b in cl) for cl in ors))
            assert hit==want;table.append(int(hit));raw_checks+=1
        S=sum(abs(v) for v in fwht(table))
        assert 0<sum(table) and S<=(1<<n)*(1<<(r//2+len(ors)));norm_checks+=1
        if trial<3:
            eps=Fraction(sum(table),2*S)
            s=max(1,(int(Fraction(n,eps))+1).bit_length())
            p=irreducible(s);q=1<<s
            assert Fraction(n-1,q)<=eps
            # independently count roots of each nonzero character
            # for a subset of small fixtures, not brute force all seed pairs.
            if trial==0:
                for mask in range(1,1<<n):
                    roots=0
                    for a in range(q):
                        z=0;power=1
                        for j in range(n):
                            if mask>>j&1:z^=power
                            power=gf_mul(power,a,p,s)
                        roots+=z==0
                    assert roots<=n-1
                    root_checks+=1
            hit=None
            for a,b in product(range(q),repeat=2):
                v=tape(a,b,n,p,s)
                if table[v]:hit=v;break
            assert hit is not None
            F,W=make(n,xs[hit],pairs,linear,target,ors,affine)
            assert val(F,W) and enc(bad)==badword
            hit_checks+=1
print("quadratic polar rank/Walsh identity tests",phase_checks)
print("actual historical marked subpack checks",raw_checks)
print("actual success spectral norm checks",norm_checks)
print("explicit finite field nonzero character root checks",root_checks)
print("deterministic actual accepted subpack hits",hit_checks)
