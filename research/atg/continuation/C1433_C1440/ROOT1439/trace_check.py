# Exact finite-table counterpart of the Boolean quotient identity, with
# disjoint prefix witness multiplicities and a negative terminal contradiction.
from itertools import product
from random import Random
rng=Random(14392); c=0
for n in range(1,5):
    X=list(product((0,1),repeat=n))
    for m in range(1,6):
        Y=list(product((0,1),repeat=m))
        for case in range(5):
            # Choose an arbitrary terminal violated-clause index per x (F unsat),
            # and arbitrary good prefix assignments. For a good prefix, one
            # terminal violation contributes 1; for bad prefix, a prefix
            # violation contributes 1. Identity is pointwise exact.
            C={x:(1,0) if rng.randrange(2) else (0,1) for x in X}
            P={y:rng.randrange(2) for y in Y}
            def A(x,y,i):return P[y]*C[x][i]
            def B(y):return 1-P[y]
            M=sum(P.values())
            for x in X:
                assert all(sum(A(x,y,i)*C[x][i] for i in range(2))+B(y)*(1-P[y])==1 for y in Y)
                coeff=[sum(P[y]*A(x,y,i) for y in Y) for i in range(2)]
                assert sum(coeff[i]*C[x][i] for i in range(2))==M;c+=1
                if M:
                    assert any(M%p for p in (2,3,5,7,11,13))
                    for p in (2,3,5,7,11,13):
                        if M%p:
                            assert sum(coeff[i]*pow(M,-1,p)*C[x][i] for i in range(2))%p==1;c+=1
print(f'{c} exact finite witness trace / modular normalization controls')
