from itertools import product
from fractions import Fraction
from random import Random
from math import prod
rng=Random(1517)

def rank(A,p=None):
    A=[[Fraction(x) if p is None else x%p for x in row] for row in A]
    m,n=len(A),len(A[0]);r=0
    for j in range(n):
        k=next((i for i in range(r,m) if A[i][j]),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]
        z=1/A[r][j] if p is None else pow(A[r][j],-1,p)
        A[r]=[x*z if p is None else (x*z)%p for x in A[r]]
        for i in range(r+1,m):
            z=A[i][j]
            A[i]=[x-z*y if p is None else (x-z*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==m:break
    return r

# Actual deterministic source comparison semantics in finite controls:
# group local signatures may differ by layer but are never independent copies.
source_count=rank_count=0
for _ in range(75):
    n=4;L=4;w=3;cut=rng.randrange(1,L)
    left=(0,1);right=(2,3)
    sigs=[[[rng.randrange(2) for x in range(3)] for i in range(n)] for l in range(L)]
    tables=[{(v,s):rng.randrange(w) for v in range(w) for s in product(range(2),repeat=n)} for l in range(L)]
    vals=list(product(range(3),repeat=2))
    def joint(x,grp,rg): return tuple(tuple(sigs[l][i][x[k]] for i,k in zip(grp,range(2))) for l in rg)
    def actual(x,y,j):
        v=0
        for l in range(L):
            s=tuple(sigs[l][i][z] for i,z in enumerate(x+y));v=tables[l][v,s]
        return int(v==j)
    LA=range(cut,L);ER=range(cut)
    alphas=set(joint(x,left,LA) for x in vals);betas=set(joint(y,right,ER) for y in vals)
    def prefix(x,beta):
        v=0
        for l in range(cut):
            s=tuple(sigs[l][i][x[i]] for i in left)+beta[l];v=tables[l][v,s]
        return v
    def suffix(v,alpha,y):
        for l in range(cut,L):
            s=alpha[l-cut]+tuple(sigs[l][i][y[i-2]] for i in right);v=tables[l][v,s]
        return v
    for j in range(w):
        A=[[actual(x,y,j) for y in vals] for x in vals]
        B=[[sum(int(joint(x,left,LA)==al and prefix(x,be)==v)*int(joint(y,right,ER)==be and suffix(v,al,y)==j)
                for al in alphas for be in betas for v in range(w)) for y in vals] for x in vals]
        assert A==B
        source_count+=len(vals)**2
        for p in (None,2,3,5):
            assert rank(A,p)<=w*len(alphas)*len(betas)
            rank_count+=1

# Actual coherent source selector grammar's equality truth matrix.
for n in range(1,7):
    words=list(product(range(2),repeat=n))
    A=[[int(x==y) for y in words] for x in words]
    assert all(rank(A,p)==2**n for p in (None,2,3,5))

# Local weight factor outputs and exact summarized source route contraction.
contract_count=0
for _ in range(60):
    # Two source groups each size 4; local output matrices are signed.
    A=[[rng.randrange(-3,4) for i in range(2)] for x in range(4)]
    B=[[rng.randrange(-3,4) for i in range(2)] for x in range(4)]
    gates=[{(v,a,b):rng.randrange(3) for v in range(3) for a,b in product(range(2),repeat=2)} for l in range(3)]
    for j in range(3):
        for i,k in product(range(2),repeat=2):
            def route(a,b):
                v=0
                for gate in gates:v=gate[v,a,b]
                return v
            direct=sum(A[x][i]*B[y][k]*int(route(x%2,y%2)==j) for x,y in product(range(4),repeat=2))
            # Sum over variable labels and route states as local factors.
            fac=sum(sum(A[x][i] for x in range(4) if x%2==a)*sum(B[y][k] for y in range(4) if y%2==b)*
                    int(gates[0][0,a,b]==u)*int(gates[1][u,a,b]==v)*int(gates[2][v,a,b]==j)
                    for a,b,u,v in product(range(2),range(2),range(3),range(3)))
            assert direct==fac
            contract_count+=1

# Integer gate splits with shared internal labels; exact product network expansion.
split_count=type_count=0
for p in (2,3,5):
    for a,b in product((1,2),repeat=2):
        L0=[[rng.randrange(-3,4) for k in range(3)] for i in range(2)]
        L1=[[rng.randrange(-3,4) for k in range(3)] for i in range(2)]
        M0=[[rng.randrange(-3,4) for j in range(2)] for k in range(3)]
        M1=[[rng.randrange(-3,4) for j in range(2)] for k in range(3)]
        L=[[L0[i][k]+p**a*L1[i][k] for k in range(3)] for i in range(2)]
        M=[[M0[k][j]+p**b*M1[k][j] for j in range(2)] for k in range(3)]
        for i,j in product(range(2),repeat=2):
            T=sum(L[i][k]*M[k][j] for k in range(3))
            terms=[(a*u+b*v,sum([L0,L1][u][i][k]*[M0,M1][v][k][j] for k in range(3)))
                   for u,v in product(range(2),repeat=2)]
            assert T==sum(p**e*z for e,z in terms)
            split_count+=1
            for N in range(1,5):
                for threshold in range(1,5):
                    Y=0
                    for word in product(terms,repeat=N):
                        e=sum(e for e,z in word)
                        if e<threshold:Y+=p**e*prod(z for e,z in word)
                    assert (T**N-Y)%p**threshold==0
                    type_count+=1
print(f"PASS {source_count} actual-signature rectangle cells; {rank_count} field rank bounds; 24 equality obstruction checks; {contract_count} actual-summary network contractions; {split_count} integral gate splits; {type_count} modular tensor-word controls")

# Demand-DAG unique extensions with shared intermediate gates and actual
# source-dependent labels; enumerate every internal assignment on tiny controls.
dag_count=0
for x,y in product(range(4),repeat=2):
    qx,qy=x%2,y%2
    v=(qx+qy)%2;w=qx*qy
    out=(v+w)%2
    extensions=[(a,b,c,d,e) for a,b,c,d,e in product(range(2),repeat=5)
                if a==qx and b==qy and c==(a+b)%2 and d==a*b and e==(c+d)%2]
    assert extensions==[(qx,qy,v,w,out)]
    dag_count+=1
print(f"PASS {dag_count} exact unique term-summary DAG extensions")
