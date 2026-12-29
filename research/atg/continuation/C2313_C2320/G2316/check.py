"""Actual normalized ROOT2311 Val/core/count, coherent Smith multiplicity, paid root channels."""
from pathlib import Path
from itertools import product, permutations, combinations, chain
from collections import Counter
from math import comb,prod
import random
cont=Path(__file__).resolve().parents[2]
src=cont/'C2305_C2312/ROOT2311/control.py'
S={'__file__':str(src)}
txt=src.read_text()
exec(txt.split('rng=random.Random(2311)')[0],S)
exec('ta='+txt.split('ta=',1)[1].split('S=[];bits=0;qs=0')[0],S)
exec('def non_taut'+txt.split('def non_taut',1)[1].split('def check_counts')[0],S)
Gs,W,Q,raw,non_taut,mono_coeff=(S[k] for k in ('Gs','W','Q','raw','non_taut','mono_coeff'))
n=len(Gs);m=max(map(len,W));C=[];B=[];U=[];X=[]
mon=[a for d in range(4) for a in combinations(range(m),d)]
for w in W:
    X.append([prod(w[k] for k in a) for a in mon])
raw_checks=0;core_sizes=[]
for i,G in enumerate(Gs):
    clauses=non_taut(raw.parse(G));fail=[[int(not any(w[j]==b for j,b in cl)) for cl in clauses] for w in W]
    row=[sum(f) for f in fail];C.append(row)
    for w,c in zip(W,row):
        assert Q.val(G,Q.mark(w))==(c==0);raw_checks+=1
    H=next(H for d in range(len(clauses)+1) for H in combinations(range(len(clauses)),d) if all(any(fail[j][k] for k in H) for j in range(i)))
    core_sizes.append(len(H));B.append([int(all(not f[k] for k in H)) for f in fail])
    d={a:0 for a in mon}
    for cl in clauses:
        for a,c in mono_coeff(cl).items():d[a]+=c
    U.append([d[a] for a in mon])
assert C==[[sum(a*b for a,b in zip(u,x)) for x in X] for u in U]
assert all(B[i][i]==1 and not any(B[i][:i]) for i in range(n))
assert len(set(c for row in C for c in row if c))>1
print('actual normalized witness transports',n,'literal historical Val cross',raw_checks,'count',C,'actual proper core sizes',core_sizes,'core target',B,flush=True)
rsrc=cont/'C2193_C2200/ROOT2199/control.py';Rspace={'__file__':str(rsrc)}
exec(rsrc.read_text().split('rng=random.Random(2199)')[0],Rspace);Ring=Rspace['Ring']
gsrc=cont/'C2297_C2304/G2300/check.py';ss={}
exec('def smith_profile'+gsrc.read_text().split('def smith_profile',1)[1].split('rng=random.Random(2300)')[0],ss);smith_profile=ss['smith_profile']
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def determinant(A):
    D=len(A[0][0])-1;out=[0]*(D*n+1)
    for pi in permutations(range(n)):
        coeff=[1]
        for i,j in enumerate(pi):coeff=conv(coeff,A[i][j])
        sign=(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))
        out=[x+sign*y for x,y in zip(out,coeff)]
    return out
def val(x,p,cap):
    if not x:return cap
    t=0
    while t<cap and x%p==0:x//=p;t+=1
    return t
def r_val(a,p,cap):return min(val(x,p,cap) for x in a)
def taylor(R,F,t,k):
    return R.evaluate([R.c(comb(i,k)*F[i]) for i in range(k,len(F))],t)
rng=random.Random(2316)
polys=nodes=coeffs=roots=0
for p,v in product((2,3,5),range(3)):
    for trial in range(8):
        A=[[(p**(v+2)*C[i][j],p**v*B[i][j],p**max(v-1,0)*(1+C[i][j]**2)) for j in range(n)] for i in range(n)]
        A=[[tuple(x+p**(v+2)*rng.randrange(-3,4) for x in a) for a in row] for row in A]
        F=determinant(A);w=min(val(x,p,100) for x in F)
        assert w<=n*v and val(F[n],p,100)==n*v
        G=[x//(p**w) for x in F]
        H=n*(v+1)+1; R=Ring(p,H,2*n)
        lo=Ring(p,v+1,2*n);xs=R.nodes(2*n)
        assert R.m==lo.m and R.f==lo.f
        mult_sum=0;coarse_sum=0
        for t in xs:
            M=[[lo.evaluate([lo.c(x) for x in a],t) for a in row] for row in A]
            profile=smith_profile(lo,M);S=sum(profile)
            descending=sorted(profile,reverse=True)
            for k in range(2*n+1):
                bound=max(0,S-sum(descending[:k]))
                assert r_val(taylor(R,F,t,k),p,H)>=bound
                coeffs+=1
            prim=[r_val(taylor(R,G,t,k),p,H) for k in range(2*n+1)]
            mu=next(k for k,x in enumerate(prim) if x==0)
            sharp=next(k for k in range(n+1) if S-sum(descending[:k])<=w)
            coarse=max(0,(S-n*v+v)//(v+1))
            assert mu>=sharp>=coarse
            mult_sum+=mu;coarse_sum+=coarse;nodes+=1
        assert coarse_sum<=mult_sum<=2*n
        roots+=mult_sum;polys+=1
print('coherent actual multi-channel determinant polynomials',polys,'unramified nodes',nodes,'Taylor precision checks',coeffs,'root multiplicities',roots,flush=True)
# Explicit root-filter monomial coefficients in actual shared normalized count features.
PB=[];features=set();dvals=[]
for i,u in enumerate(U):
    roots=set(C[i][:i]);dvals.append(prod(roots));P={():1}
    for a in roots:
        T={}
        for e,x in P.items():
            T[e]=T.get(e,0)+a*x
            for j,c in enumerate(u):
                if c:
                    k=tuple(sorted(e+(j,)));T[k]=T.get(k,0)-c*x
        P={e:x for e,x in T.items() if x}
    PB.append(P);features.update(P)
    for j,x in enumerate(X):
        assert sum(c*prod(x[k] for k in e) for e,c in P.items())==prod(a-C[i][j] for a in roots)
def convolve(A,B):
    out=Counter()
    for a,c in A.items():
        for b,d in B.items():out[a+b]+=c*d
    return out
capacity=tens=inject=0
for p in (2,3,5):
    vi=[val(x,p,100) for x in dvals];tau=[min(val(P.get(e,0),p,100) for P in PB) for e in features]
    for H in range(1,6):
        assert sum(max(0,H-t) for t in vi)<=sum(max(0,H-t) for t in tau)
        capacity+=1
        if H<=2:
            # Actual triangular count-root array, verify all p-choice column sums.
            AA=[[prod(a-C[i][j] for a in set(C[i][:i])) for j in range(n)] for i in range(n)]
            # Limit exact enumeration when p^(H*n) exceeds 200k.
            ranges=[range(p**max(0,H-t)) for t in vi]
            if prod(map(len,ranges))<=200000:
                seen=set()
                for digit in product(*ranges):
                    y=tuple(sum(a*b for a,b in zip(row,digit))%(p**H) for row in AA)
                    assert y not in seen;seen.add(y);inject+=1
        for k in (2,3):
            left=right=Counter({0:1})
            for _ in range(k):left=convolve(left,Counter(vi));right=convolve(right,Counter(tau))
            assert sum(max(0,H-t)*c for t,c in left.items())<=sum(max(0,H-t)*c for t,c in right.items())
            tens+=1
print('actual root-filter common monomial features',len(features),'base capacity',capacity,'tensor convolution',tens,'p-digit injective combinations',inject)
