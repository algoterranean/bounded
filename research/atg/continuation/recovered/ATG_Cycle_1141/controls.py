from itertools import product

def rank_mod(A,q):
    A=[row[:] for row in A]; m=len(A); n=len(A[0]); r=0
    for j in range(n):
        i=next((i for i in range(r,m) if A[i][j]%q),None)
        if i is None: continue
        A[r],A[i]=A[i],A[r]
        a=pow(A[r][j],-1,q); A[r]=[(a*x)%q for x in A[r]]
        for i in range(r+1,m):
            a=A[i][j]; A[i]=[(x-a*y)%q for x,y in zip(A[i],A[r])]
        r+=1
    return r

nchecks=0
for n in range(1,11):
    for s in product((0,1),repeat=n):
        tag=[0]+[i+1 if s[i] else 0 for i in range(n)]
        mat=[[int(a==b) for b in range(n+1)] for a in tag]
        for q in (2,3,5,7):
            assert rank_mod(mat,q)==1+sum(s); nchecks+=1
        for i in range(n):
            assert mat[0][0]*mat[i+1][i+1]-mat[0][i+1]*mat[i+1][0]==s[i]
            nchecks+=1

guard_checks=0
for r in range(1,9):
    for inp in product((0,1),repeat=r):
        for orig in product((0,1),repeat=r):
            # truth values of prior witness and original output checks
            old=any(not a or b for a,b in zip(inp,orig))
            new=[b if all(inp[:i]) else False for i,b in enumerate(orig)]
            assert not old or any(not a or b for a,b in zip(inp,new))
            guard_checks+=1
print(f"{nchecks} rank/minor checks; {guard_checks} disjunction controls")
