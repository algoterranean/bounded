from itertools import product, combinations_with_replacement
from random import Random

# Actual rank-one points (all F from small literal clauses, every local ring).
rng=Random(1461); count=0; identities=0; ideal=0
for mod in (2,3,4,5,8,9,16,25):
    assert [a for a in range(mod) if (a*a-a)%mod==0]==[0,1]
    for x in product((0,1),repeat=3):
        X=(1,)+x
        T={(i,j,k):X[i]*X[j]*X[k] for i,j,k in product(range(4),repeat=3)}
        for clause in product(range(1,7), repeat=3):
            factors=[(1-X[(l+1)//2]) if l%2 else X[(l+1)//2] for l in clause]
            # positive literal = 1-x; negative = x; zero index for constants
            fs=[[(0,1),((l+1)//2,-1)] if l%2 else [((l+1)//2,1)] for l in clause]
            L=sum(a*b*c*T[i,j,k] for (i,a),(j,b),(k,c) in product(*fs));
            assert (L-factors[0]*factors[1]*factors[2])%mod==0
            count+=1
# reverse identity on arbitrary tensor entries, no constraint assumptions
for _ in range(2000):
    T={(i,j,k):rng.randrange(-9,10) for i,j,k in product(range(4),repeat=3)}
    x=lambda i:T[i,0,0]
    for i,j,k in product(range(1,4),repeat=3):
        lhs=x(i)*x(j)*x(k)-T[i,j,k]
        rhs=x(i)*x(j)*(x(k)-T[0,0,k])+x(i)*(x(j)-T[0,j,0])*T[0,0,k]+(x(i)*T[0,j,0]-T[i,j,0])*T[0,0,k]+T[i,j,0]*T[0,0,k]-T[i,j,k]
        assert lhs==rhs; identities+=1
# Integral ideal identity telescoping literal factors for chosen falsified clause.
# Evaluate at arbitrary non-Boolean integer x: delta*l^2 vs delta*l.
for a in product((0,1),repeat=3):
    for indices in product(range(3),repeat=3):
        for x in product(range(-2,3),repeat=3):
            l=[x[i] if a[i] else 1-x[i] for i in range(3)]
            d=l[0]*l[1]*l[2]; prev=d; correction=0
            # Sequential multiplication: previous polynomial retains a selected factor l[i].
            for k,i in enumerate(indices):
                q=1
                for j in range(3):
                    if j!=i:q*=l[j]
                for j in indices[:k]:q*=l[j]
                correction+=q*(x[i]*x[i]-x[i]); prev*=l[i]
            assert prev-d==correction; ideal+=1
print(count,'local clause points;',identities,'unrestricted integer reverse identities;',ideal,'integer Boolean-ideal telescopes')
