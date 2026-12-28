from itertools import product

def rank_mod(A, q):
    A = [r[:] for r in A]; m = len(A); n = len(A[0]); rank = 0
    for j in range(n):
        pivot = next((i for i in range(rank,m) if A[i][j] % q),None)
        if pivot is None: continue
        A[rank],A[pivot]=A[pivot],A[rank]
        inv=pow(A[rank][j],-1,q)
        A[rank]=[(v*inv)%q for v in A[rank]]
        for i in range(m):
            if i!=rank:
                k=A[i][j]; A[i]=[(a-k*b)%q for a,b in zip(A[i],A[rank])]
        rank+=1
    return rank

rank_checks=0
for n in range(1,6):
    for f in product(range(n),repeat=n):
        M=[[int(a==b) for b in range(n)] for a in f]
        for q in (2,3,5,7):
            assert rank_mod(M,q)==len(set(f))
            rank_checks+=1
# Show that the ordinary bit-output matrix of a full-range identity
# map has rank only k; the one-hot support matrix has rank 2^k.
for k in range(1,9):
    A=[[(a>>j)&1 for j in range(k)] for a in range(1<<k)]
    assert rank_mod(A,2)==k
    assert len(set(map(tuple,A)))==2**k
print(f'{rank_checks} finite one-hot rank tests; 8 identity-map regressions')
