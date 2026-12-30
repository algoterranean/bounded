"""GF(3) cross interpolation on ordered programs, exact rank checks, and proof identities."""
from itertools import product,combinations
from random import Random
R=Random(1418);P=3

def dot(a,b):return sum(x*y for x,y in zip(a,b))%P
def vm(v,A):return [dot(v,c) for c in zip(*A)]
def rref(a,n=None):
    a=[[x%P for x in r] for r in a];n=len(a[0]) if n is None and a else (n or 0);k=0
    for j in range(n):
        p=next((i for i in range(k,len(a)) if a[i][j]),None)
        if p is None:continue
        a[k],a[p]=a[p],a[k];a[k]=[x*pow(a[k][j],-1,P)%P for x in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:c=a[i][j];a[i]=[(x-c*y)%P for x,y in zip(a[i],a[k])]
        k+=1
    return a[:k]
def rank(a):return len(rref(a))
def inv(a):
    n=len(a);I=[[int(i==j) for j in range(n)] for i in range(n)];b=rref([r+s for r,s in zip(a,I)],n);assert [r[:n] for r in b]==I;return [r[n:] for r in b]
def kron(A,B):return [[a*b%P for a in r for b in s] for r in A for s in B]
def kv(a,b):return [x*y%P for x in a for y in b]
# Program representation uses actual evaluation matrices M(0),M(1).
def evaluate(F,z):
    a,ms,b=F
    for i,t in enumerate(z):a=vm(a,ms[i][t])
    return dot(a,b)
def restrict(F,fixed):
    a,ms,b=F;return a,[(pair[fixed[i]],pair[fixed[i]]) if i in fixed else pair for i,pair in enumerate(ms)],b
def multiply(F,G):
    a,A,b=F;c,B,d=G;return kv(a,c),[(kron(x,u),kron(y,v)) for (x,y),(u,v) in zip(A,B)],kv(b,d)

def nonzero(terms,fixed):
    # Sum of programs as implicit direct sum; exact reachable row-state span.
    ds=[len(F[0]) for c,F in terms];off=[0]
    for d in ds:off.append(off[-1]+d)
    row=[c*x%P for c,F in terms for x in F[0]];basis=rref([row]);N=len(terms[0][1][1]);ends=[x for c,F in terms for x in F[2]]
    for i in range(N):
        cand=[]
        for v in basis:
            for t in ([fixed[i]] if i in fixed else [0,1]):
                cand.append([z for j,(c,F) in enumerate(terms) for z in vm(v[off[j]:off[j+1]],F[1][i][t])])
        basis=rref(cand)
    return any(dot(v,ends) for v in basis)
def find(terms):
    assert nonzero(terms,{})
    fixed={}
    for i in range(len(terms[0][1][1])):
        fixed[i]=0
        if not nonzero(terms,fixed):fixed[i]=1
    return tuple(fixed[i] for i in range(len(fixed)))
def merge(x,y,xpos,ypos):
    z=[0]*(len(x)+len(y))
    for i,b in zip(xpos,x):z[i]=b
    for i,b in zip(ypos,y):z[i]=b
    return tuple(z)
def cross(F,xpos,ypos,cap):
    X=[];Y=[];H=[]
    while True:
        terms=[(1,F)]
        if X:
            I=inv(H)
            LF=[restrict(F,dict(zip(ypos,y))) for y in Y]
            RF=[restrict(F,dict(zip(xpos,x))) for x in X]
            for i in range(len(X)):
                for j in range(len(X)):
                    if I[i][j]:terms.append((-I[i][j]%P,multiply(LF[i],RF[j])))
        if not nonzero(terms,{}):return X,Y,False
        z=find(terms);assert sum(c*evaluate(G,z) for c,G in terms)%P
        X.append(tuple(z[i] for i in xpos));Y.append(tuple(z[i] for i in ypos))
        H=[[evaluate(F,merge(x,y,xpos,ypos)) for y in Y] for x in X];assert rank(H)==len(X)
        if len(X)>cap:return X,Y,True

def random_prog(N,w):
    M=lambda:[[R.randrange(P) for _ in range(w)] for _ in range(w)]
    return [R.randrange(P) for _ in range(w)],[(M(),M()) for _ in range(N)],[R.randrange(P) for _ in range(w)]

def eq_prog(n):
    X=([[1,0],[0,0]],[[0,1],[0,0]]);Y=([[1,0],[0,0]],[[0,0],[1,0]])
    return [1,0],[m for _ in range(n) for m in (X,Y)],[1,0]
checks=0;entry_checks=0
for j in range(20):
    N=R.randrange(2,7);w=2;F=random_prog(N,w);xpos=sorted(R.sample(range(N),R.randrange(1,N)));ypos=[i for i in range(N) if i not in xpos]
    xs=list(product((0,1),repeat=len(xpos)));ys=list(product((0,1),repeat=len(ypos)))
    E=[[evaluate(F,merge(x,y,xpos,ypos)) for y in ys] for x in xs];r=rank(E)
    runs=sum(i==0 or i-1 not in ypos for i in ypos);assert r<=w**(2*runs)
    X,Y,bad=cross(F,xpos,ypos,r);assert not bad and len(Y)==r;checks+=1
    if r:
        X,Y,bad=cross(F,xpos,ypos,r-1);assert bad and len(Y)==r;checks+=1
    entry_checks+=len(xs)*len(ys)
for n in range(1,4):
    F=eq_prog(n);xpos=list(range(0,2*n,2));ypos=list(range(1,2*n,2));X,Y,bad=cross(F,xpos,ypos,2**n-1)
    assert bad and len(Y)==2**n;checks+=1
print(f'implicit cross interpolation / overflow controls={checks}; explicit validation entries={entry_checks}')

# Resolution Boolean violation identities (including shared literals/tautologies).
def violation(c,a):
    return int(all(a[i]!=sg for i,sg in c))
reschecks=0
for _ in range(100):
    n=4;k=R.randrange(n);A=[(R.randrange(n),R.randrange(2)) for _ in range(R.randrange(5))];B=[(R.randrange(n),R.randrange(2)) for _ in range(R.randrange(5))]
    for a in product((0,1),repeat=n):
        assert violation(A+B,a)==(violation(B,a)*violation(A+[(k,1)],a)+violation(A,a)*violation(B+[(k,0)],a))%P
        reschecks+=1

# Exact actual marked parity-clause grammar and sign recurrence on small odd-charge graphs.
from pathlib import Path
import sys
sys.dont_write_bytecode=True
base=Path(__file__).resolve().parents[2]
# Reuse original implicit rank-one coordinate DP source without executing its test loops.
code=(base/'C1409_C1416'/'ROOT1415'/'catalog_check.py').read_text()
ns={};exec(code.split('controls=0')[0],ns)
row_dp=ns['row_dp'];multiply_t=ns['multiply']

def raw(f):
    b=[]
    for c in f:
        b += [0,0,0]
        for j,p in c:b += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        b += [0,0,1]
    return tuple(b+[1])
def parse_raw(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;c=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
        i+=3;f.append(c)
    return f

def parity_data(F):
    data={}
    for clause in parse_raw(F):
        supp=tuple(sorted(i for i,p in clause));assert len(set(supp))==len(clause)
        a=tuple(int(not p) for i,p in sorted(clause));data.setdefault(supp,set()).add(a)
    out=[]
    for supp,patterns in data.items():
        charges=[b for b in (0,1) if patterns=={a for a in product((0,1),repeat=len(supp)) if sum(a)%2!=b}]
        assert len(charges)==1;out.append((supp,charges[0]))
    edges={i for supp,b in out for i in supp};assert all(sum(i in s for s,b in out)==2 for i in edges)
    assert sum(b for s,b in out)%2==1
    return out

def neg(t):return ((-t[0])%3,t[1])
def coords_identity(terms):return all(sum(r)%3==0 for r in row_dp(terms))
catchecks=0;rawchecks=0
for n in range(3,8,2):
    graphs=[[(i,(i+1)%n) for i in range(n)],list(combinations(range(n),2))]
    for edges in graphs:
        m=len(edges);charges=[1]*n;supports=[[i for i,e in enumerate(edges) if v in e] for v in range(n)];clauses=[]
        for supp,b in zip(supports,charges):
            clauses.extend([[(i,not a) for i,a in zip(supp,bits)] for bits in product((0,1),repeat=len(supp)) if sum(bits)%2!=b])
        assert parse_raw(raw(clauses))==clauses
        groups=parity_data(raw(clauses));assert groups==[(tuple(s),b) for s,b in zip(supports,charges)];rawchecks+=1
        one=(1,tuple((1,0) for _ in range(m)));T=one;c=1
        for supp,b in groups:
            sigma=(-1)**b%3;S=(1,tuple((1,1) if i in supp else (1,0) for i in range(m))) # 1-2x = 1+x mod3
            indicators=[]
            for bits in product((0,1),repeat=len(supp)):
                if sum(bits)%2!=b:
                    by=dict(zip(supp,bits));indicators.append((2*sigma%3,tuple((0,1) if by[i] else (1,2) if i in by else (1,0) for i in range(m)))) if len(supp)==m else indicators.append((2*sigma%3,tuple(((0,1) if by[i] else (1,2)) if i in by else (1,0) for i in range(m))))
            assert coords_identity([S,(-sigma%3,one[1])]+indicators)
            Tnew=multiply_t(S,T);cnew=c*sigma%3
            # (Tnew-cnew) - S(T-c) - c(S-sigma)=0, exact implicit coordinates
            assert coords_identity([Tnew,(-cnew%3,one[1]),neg(multiply_t(S,T)),(c%3,S[1]),(-c%3,S[1]),(c*sigma%3,one[1])])
            T,c=Tnew,cnew;catchecks+=2
        assert coords_identity([T,neg(one)]) and c==2;catchecks+=1
print(f'Boolean resolution product identities={reschecks}; exact raw parity grammar controls={rawchecks}; implicit parity catalog recurrence controls={catchecks}')
