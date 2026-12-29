from pathlib import Path
from fractions import Fraction as Qq
from itertools import product,combinations
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q
# A deliberately limited actual finite learner: each nominated input is a
# genuine raw formula and challenge is an actual witness. It is not universal.
tau=((2,0),(2,1))
Fs=[enc((((0,0),),tau)),enc((((1,1),),tau)),enc((((2,1),),)),enc((((0,1),),tau))]
Ws=[(0,0,0),(0,1,0),(0,1,1),(1,1,1)]
S=[];pairs=[];qbits=passes=queries=0
for turn in range(5):
    E,ep,u=compile_portfolio(S)
    passes+=1
    for F,w in zip(Fs,Ws):
        assert Q.val(F,Q.mark(w))
        z,known,T=run_portfolio(E,ep,u,S,F)
        queries+=1;qbits+=len(z)
        if not Q.qcheck(E,u,F,Q.mark(w),z,ep):
            assert known is None and all(not Q.val(F,Q.mark(v)) for v in S)
            assert Q.val(F,Q.mark(w))
            pairs.append((F,w));S.append(w);break
    else:
        break
assert len(S)==4 and passes==5
V=[[int(Q.val(F,Q.mark(w))) for _,w in pairs] for F,_ in pairs]
assert all(V[i][i]==1 and all(V[i][j]==0 for j in range(i)) for i in range(4))
assert any(V[i][j] for i in range(4) for j in range(i+1,4))
print('actual winning-like limited learner portfolio restarts',passes,'promotions',len(pairs),'Q packets',queries,'bits',qbits,'literal matrix',V,flush=True)

def det(M):
    A=[list(map(Qq,row)) for row in M];sg=1;d=Qq(1);n=len(A)
    for i in range(n):
        t=next((j for j in range(i,n) if A[j][i]),None)
        if t is None:return Qq(0)
        if t!=i:A[t],A[i]=A[i],A[t];sg=-sg
        x=A[i][i];d*=x
        for j in range(i+1,n):
            if A[j][i]:
                z=A[j][i]/x
                for k in range(i,n):A[j][k]-=z*A[i][k]
    return sg*d

def best_minor(M):
    N=len(M)
    for r in range(N,0,-1):
      best=Qq(0);chosen=None
      for I in combinations(range(N),r):
       for J in combinations(range(N),r):
        d=abs(det([[M[i][j] for j in J] for i in I]))
        if d>best:best=d;chosen=I,J
      if best:return r,*chosen,best
    raise AssertionError('zero matrix')

def mdist(x,phase=Qq(0)):
    v=x-phase;n=v.numerator//v.denominator
    return min(abs(v-n),abs(v-(n+1)))

def packing(M,p):
    n=len(M);eps=Qq(1,4*p*n)
    assert all(mdist(M[i][i],Qq(1,p))<=eps and all(mdist(M[i][j])<=eps for j in range(i)) for i in range(n))
    r,I,J,best=best_minor(M)
    B=[[M[i][j] for j in J] for i in I]
    base=det(B);assert base
    # Check actual row reconstruction by maximal-volume Cramer's coefficients.
    for i in range(n):
        coeff=[]
        for k in range(r):
            nB=[list(row) for row in B];nB[k]=[M[i][j] for j in J]
            c=det(nB)/base;assert abs(c)<=1;coeff.append(c)
        for j in range(n):assert sum((coeff[k]*M[I[k]][j] for k in range(r)),Qq(0))==M[i][j]
    H=max(Qq(1),max(abs(x) for row in M for x in row))
    cells=set();subsets=[];lower_checks=0
    for s in product((0,1),repeat=n):
        sums=tuple(sum((M[i][j]*s[j] for j in range(n)),Qq(0)) for i in I)
        cell=tuple(int((v+n*H)*(2*p*r)) for v in sums)
        assert cell not in cells;cells.add(cell);subsets.append((s,sums))
    for k,(s,v) in enumerate(subsets):
      for t,w in subsets[:k]:
        i=max(j for j in range(n) if s[j]!=t[j])
        diff=sum((M[i][j]*(s[j]-t[j]) for j in range(n)),Qq(0))
        assert mdist(diff)>=Qq(3,4*p)
        assert max(abs(a-b) for a,b in zip(v,w))>=Qq(3,4*p*r)
        lower_checks+=1
    cap=int(4*p*r*n*H)+1;assert 2**n<=cap**r
    return n,r,len(cells),lower_checks,H

mats=[]
for p in (2,3,5):
    mats.append(([[Qq(x,p) for x in row] for row in V],p))
    # Arbitrary upper phases completely unrelated to literal V.
    mats.append(([[Qq(1,p) if i==j else Qq((-1)**(i+j),8*p*4) if i>j else Qq(i+j+1,7) for j in range(4)] for i in range(4)],p))
    for n in (3,5):
        b=4*p*n+1
        mats.append(([[Qq(b)**(j-i)/p for j in range(n)] for i in range(n)],p))
        # Rank-two direct block of geometric lifts, with no restriction on upper bits.
        cut=n//2
        mats.append(([[Qq(b)**(j-i)/p if (i<cut)==(j<cut) else Qq(0) for j in range(n)] for i in range(n)],p))
checks=cells=0;counts=[]
for M,p in mats:
    n,r,s,t,H=packing(M,p);checks+=t;cells+=s;counts.append((p,n,r))
print('one-sided phase exact maximal-minor/subset-packing controls',len(mats),'subset sums',cells,'pair checks',checks,'(p,N,r)',counts)
# Stronger p-ary digit-sum injectivity (same one-sided guard; full norm
# volume bound itself is mathematical, here check all p^N points).
pchecks=0
for p in (2,3,5,7):
    n=3;b=4*p*(p-1)*n+1
    M=[[Qq(b)**(j-i)/p for j in range(n)] for i in range(n)]
    sums=set()
    for d in product(range(p),repeat=n):
        v=tuple(sum((M[i][j]*d[j] for j in range(n)),Qq(0)) for i in range(n))
        assert v not in sums;sums.add(v)
    assert len(sums)==p**n
    H=max(Qq(1),max(abs(x) for row in M for x in row))
    assert p**n <= 1+Qq(8*p*(p-1)*n,3)*H
    pchecks+=len(sums)
print('one-sided p-ary full-norm distinct sum controls',pchecks)
