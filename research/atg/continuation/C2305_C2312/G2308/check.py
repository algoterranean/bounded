"""Scalar two-state weights of actual ROOT2303 promoted Val, exact ring controls."""
from pathlib import Path
import random,sys
from itertools import permutations,product
from fractions import Fraction
cont=Path(__file__).resolve().parents[2]
src=cont/'C2297_C2304/ROOT2303/control.py'
S={'__file__':str(src)}
if '--raw-only' in sys.argv:
    exec(src.read_text().split('S=[];pairs=[]')[0],S)
    Fs,Ws,Q=S['Fs'],S['Ws'],S['Q']
    S['V']=[[int(Q.val(F,Q.mark(w))) for w in Ws] for F in Fs]
    assert all(S['V'][i][i]==1 and all(S['V'][i][j]==0 for j in range(i)) for i in range(len(Fs)))
    print('actual historical raw Val checks',len(Fs)*len(Ws),flush=True)
else:
    exec(src.read_text().split('def det(M):')[0],S)
V=S['V']; N=len(V)
rsrc=cont/'C2193_C2200/ROOT2199/control.py'
Rspace={'__file__':str(rsrc)}
exec(rsrc.read_text().split('rng=random.Random(2199)')[0],Rspace)
Ring=Rspace['Ring']
gsrc=cont/'C2297_C2304/G2300/check.py'
ss={'Ring':Ring}
exec('def smith_profile'+gsrc.read_text().split('def smith_profile',1)[1].split('rng=random.Random(2300)')[0],ss)
smith_profile=ss['smith_profile']
rng=random.Random(2308)
# Solve V u=1 by backward substitution, since V upper triangular with unit diagonal.
u=[0]*N
for i in reversed(range(N)):u[i]=1-sum(V[i][j]*u[j] for j in range(i+1,N))
sigma=sum(u)
assert all(sum(V[i][j]*u[j] for j in range(N))==1 for i in range(N))
def det(R,M):
    total=R.z
    for perm in permutations(range(len(M))):
        t=R.o
        for i,j in enumerate(perm):t=R.mul(t,M[i][j])
        if sum(perm[i]>perm[j] for i in range(len(M)) for j in range(i+1,len(M)))%2:t=R.neg(t)
        total=R.add(total,t)
    return total
def power(R,a,k):
    z=R.o
    for _ in range(k):z=R.mul(z,a)
    return z
controls=nodes=perturb=conds=tensor_checks=0
for p,v,D in product((2,3,5),range(3),(1,2,3)):
    r=Ring(p,v+1,2*D); xs=r.nodes(2*D); assert len(xs)==2*D+1
    for regime in range(3):
        if v==0 and regime!=2:continue
        for trial in range(5):
            a=[p**v*rng.randrange(-4,5) for i in range(D+1)]
            b=[p**v*rng.randrange(-4,5) for i in range(D+1)]
            d=rng.randrange(D+1)
            a[d]=p**(v+1)*rng.randrange(-4,5);b[d]=p**v*(1+p*rng.randrange(-2,3))
            j=(d+1)%(D+1)
            if regime==0:b[j]=p**(v-1)
            if regime==1:a[j]=p**(v-1)
            central=[[r.c(a[d]+b[d]*x) for x in row] for row in V]
            assert smith_profile(r,central)==[v]*N
            good=[]
            for t in xs:
                A=r.evaluate([r.c(x) for x in a],t); B=r.evaluate([r.c(x) for x in b],t)
                M=[[r.add(A,r.mul(B,r.c(x))) for x in row] for row in V]
                assert det(r,M)==r.mul(power(r,B,N-1),r.add(B,r.mul(A,r.c(sigma))))
                prof=smith_profile(r,M)
                if sum(prof)<=N*v:
                    rate=sum(Fraction(1,2)**(x-v) for x in prof);assert rate>=N
                    good.append(prof)
                if p==2 and v==1:
                    assert sum(prof)==2*N-sum(x==0 for x in prof)-sum(x<2 for x in prof)
                # Independent integral polynomial coefficient perturbations remain invisible at cutoff.
                MP=[[r.evaluate([r.c(a[k]+b[k]*V[i][j]+p**(v+1)*rng.randrange(-4,5)) for k in range(D+1)],t)
                    for j in range(N)] for i in range(N)]
                assert smith_profile(r,MP)==prof
                nodes+=1;perturb+=1
            assert good
            # For selected good node, tensor valuation count >=(N-1)^k.
            assert any(sum(x<=v for x in pr)>=N-1 for pr in good)
            for pr in good:
                for k in (2,3):
                    if sum(x<=v for x in pr)>=N-1:
                        assert sum(sum(t)<=v*k for t in product(pr,repeat=k))>=(N-1)**k
                        tensor_checks+=1
            controls+=1
            conds+=len(good)
print('actual V',V,'sigma',sigma,'weight polynomials',controls,'residue-node profiles',nodes,'coherent perturbations',perturb,'good nodes',conds,'tensor survivor checks',tensor_checks)
# More general low-factor baseline (at arbitrary paid node).
baseline=0
for p,v,q in product((2,3,5),range(3),range(1,N)):
    r=Ring(p,v+1,2)
    for beta in range(v+1):
        for _ in range(8):
            L=[[rng.randrange(r.M) for _ in range(q)] for _ in range(N)]
            R=[[rng.randrange(r.M) for _ in range(N)] for _ in range(q)]
            M=[[r.c(p**beta*V[i][j]+sum(L[i][k]*R[k][j] for k in range(q))) for j in range(N)] for i in range(N)]
            profile=smith_profile(r,M)
            assert sum(x<=beta for x in profile)>=N-q
            assert sum(profile)<=(N-q)*beta+q*(v+1)
            baseline+=1
print('low-factor baseline controls',baseline)
