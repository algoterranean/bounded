"""Independent review: integer node profiles via p-local rational elimination;
globally fixed coefficient perturbations, exact tensor matrices, no G2308 math helper."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(42308)

def vp(x,p):
    if not x:return 999
    if isinstance(x,F):
        return vp(x.numerator,p)-vp(x.denominator,p)
    v=0
    while x%p==0:x//=p;v+=1
    return v

def profile(A,p,s):
    # Gaussian Smith over the p-local rationals: choose minimum valuation globally
    # in the residual, then eliminate. All multipliers are p-integral.
    B=[list(map(F,row)) for row in A]; n=len(B);out=[]
    for k in range(n):
        v,i,j=min((vp(B[i][j],p),i,j) for i in range(k,n) for j in range(k,n))
        if v>=s:return out+[s]*(n-k)
        B[k],B[i]=B[i],B[k]
        for row in B:row[k],row[j]=row[j],row[k]
        for i in range(k+1,n):
            fac=B[i][k]/B[k][k]; assert vp(fac,p)>=0
            for j in range(k,n):B[i][j]-=fac*B[k][j]
        out.append(v)
    return out

def tensor(A,B):
    return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def ev(a,x):return sum(c*x**i for i,c in enumerate(a))

control=nodes=tensors=perturbations=0
actual=[[1,1,1,0],[0,1,1,1],[0,0,1,1],[0,0,0,1]]
for p,v,D in product((2,3,5,7),(0,1,2),(0,1,2)):
    if p<=2*D:continue
    for regime in range(3):
        if (v==0 or D==0) and regime!=2:continue
        for trial in range(3):
            n=rng.randrange(2,4)
            V=[[int(i==j or (i<j and rng.randrange(2))) for j in range(n)] for i in range(n)]
            if trial==2:V=actual;n=4
            a=[p**v*rng.randrange(-3,4) for _ in range(D+1)];b=a.copy();d=rng.randrange(D+1)
            a[d]=p**(v+1)*rng.randrange(-3,4);b[d]=p**v*(1+p*rng.randrange(-2,3))
            j=(d+1)%(D+1)
            if regime==0:b[j]=p**(v-1)
            if regime==1:a[j]=p**(v-1)
            central=[[a[d]+b[d]*x for x in row] for row in V]
            assert profile(central,p,v+1)==[v]*n
            # Scalar matrix polynomial perturbation fixed ONCE across all p residue nodes.
            delta=[[[p**(v+1)*rng.randint(-4,4) for _ in range(D+1)] for j in range(n)] for i in range(n)]
            good=[]
            for x in range(p):
                M=[[ev(a,x)+ev(b,x)*t for t in row] for row in V]
                P=profile(M,p,v+1)
                M2=[[M[i][j]+ev(delta[i][j],x) for j in range(n)] for i in range(n)]
                assert profile(M2,p,v+1)==P
                perturbations+=1;nodes+=1
                if sum(P)<=n*v and sum(t<=v for t in P)>=n-1:good.append(M)
            assert good
            M=good[0]
            T=tensor(M,M);pr=profile(T,p,2*v+1)
            assert sum(t<=2*v for t in pr)>=(n-1)**2
            control+=1;tensors+=1
print('independent exact rational-local profiles; polynomial families',control,'nodes',nodes,
      'globally coherent node perturbations',perturbations,'explicit tensor matrix Smith checks',tensors)
