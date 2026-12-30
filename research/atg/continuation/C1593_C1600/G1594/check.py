from itertools import product
from math import comb
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1594)
def W(n,p):return list(product(range(p),repeat=n))
def mv(A,x,q):return tuple(sum(a*b for a,b in zip(r,x))%q for r in A)
def valp(x,p,h):
    if x==0:return h
    a=0
    while x%p==0:a+=1;x//=p
    return a
def smith_image(A,p,h):
    q=p**h;A=[list(r) for r in A];m=len(A)
    if not m:return 1
    n=len(A[0]);j=0;out=1
    while j<m and j<n:
        a,i,k=min((valp(A[i][k],p,h),i,k) for i in range(j,m) for k in range(j,n))
        if a==h:break
        A[j],A[i]=A[i],A[j]
        for r in A:r[j],r[k]=r[k],r[j]
        pp=p**a;u=pow(A[j][j]//pp,-1,q)
        A[j]=[v*u%q for v in A[j]]
        assert A[j][j]==pp
        for i in range(j+1,m):
            c=A[i][j]//pp;A[i]=[(x-c*y)%q for x,y in zip(A[i],A[j])]
        for k in range(j+1,n):
            c=A[j][k]//pp
            for i in range(m):A[i][k]=(A[i][k]-c*A[i][j])%q
        out*=p**(h-a);j+=1
    return out
base=fibre=image=0
for p,h in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    q=p**h
    for _ in range(36):
        n=2;s=[rng.randrange(h+1) for i in range(n)]
        # s=h denotes zero equation; build consistent rhs.
        y0=rng.choice(W(n,q));d=tuple(p**a*x%q for a,x in zip(s,y0))
        seeds=list(product(*(range(p**a) for a in s)))
        Y=[tuple((yy%p**(h-a)+p**(h-a)*t)%q for yy,a,t in zip(y0,s,ts)) for ts in seeds]
        assert len(set(Y))==len(Y)
        assert set(Y)=={y for y in W(n,q) if tuple(p**a*x%q for a,x in zip(s,y))==d};base+=1
        # invertible triangular column map V, actual joint quotient O.
        c=rng.randrange(q);V=[[1,c],[0,1]]
        X=[mv(V,y,q) for y in Y];assert len(set(X))==len(X)
        O=[rng.choice(W(n,q)) for _ in range(2)]
        obs=[mv(O,x,q) for x in X]
        gen=[mv(O,mv(V,tuple(p**(h-a)%q if j==i else 0 for j in range(n)),q),q) for i,a in enumerate(s)]
        I=smith_image(list(zip(*gen)),p,h);assert I==len(set(obs));image+=1
        for z in set(obs):
            assert obs.count(z)*I==len(X);fibre+=1
# Newton coefficient degree on actual p-ary digit modular congruences
degree=0
for p,h,n in [(2,1,4),(2,2,5),(3,1,4),(3,2,5),(5,1,3)]:
    q=p**h;D=q-1;pts=W(n,p)
    for _ in range(8):
        a=rng.choice(W(n,q));b=rng.randrange(q);c=rng.randrange(q)
        f=lambda x:int((sum(ai*xi for ai,xi in zip(a,x))+c-b)%q==0)
        for alpha in pts:
            if sum(alpha)<=D:continue
            v=0
            for t in product(*(range(z+1) for z in alpha)):
                cc=1
                for ai,ti in zip(alpha,t):cc*=comb(ai,ti)
                v+=(-1)**(sum(alpha)-sum(t))*cc*f(t)
            assert v%p==0;degree+=1
# Mixed-field Boolean Boolean indicator with separate bounds
mixed=0
for _ in range(120):
    X=W(3,2);Y=W(2,3);a=rng.choice(W(3,2));b=rng.choice(W(2,3));c=rng.randrange(2);d=rng.randrange(3)
    # Actual joint predicate may use either conjunction or OR of affine congruences.
    op=rng.randrange(2)
    f=lambda x,y:((sum(u*v for u,v in zip(a,x))%2==c) and (sum(u*v for u,v in zip(b,y))%3==d)) if op else ((sum(u*v for u,v in zip(a,x))%2==c) or (sum(u*v for u,v in zip(b,y))%3==d))
    hit=sum(f(x,y) for x in X for y in Y)
    if hit: assert hit*2*3**2>=len(X)*len(Y);mixed+=1
# Original raw verifier on actual ring-decoded candidate words (finite tiny truth-table compile).
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
raw=positive=0
for _ in range(80):
    q=4;n=2;d=rng.randrange(q);a=rng.choice(W(n,q));b=rng.randrange(q)
    def dec(x):return tuple((v>>j)&1 for v in x for j in range(2))
    def und(w):return tuple(w[2*i]+2*w[2*i+1] for i in range(n))
    def accept(x):return (2*x[0]-d)%q==0 and sum(ai*xi for ai,xi in zip(a,x))%q==b
    F=[tuple((j,1-bit) for j,bit in enumerate(w)) for w in W(4,2) if not accept(und(w))]
    F.append(((3,0),(3,1)));rawF=Nw.encode_formula(F)
    baseX=[x for x in W(n,q) if (2*x[0]-d)%q==0]
    good=[x for x in baseX if Nw.raw_verify(rawF,dec(x))]
    assert set(good)=={x for x in baseX if accept(x)};raw+=1
    if good:positive+=1
print(f"exact Smith base charts {base}; actual image cardinalities {image}; uniform fibres {fibre}; p-ary congruence degrees {degree}; mixed field density {mixed}; actual raw residue candidates {raw}, positive {positive}")
