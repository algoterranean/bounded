"""Finite controls for fixed prime-power rectangular trace compiler and interval lattice counts.
The actual internal proof is in cycle884.md; these are ordinary Python checks.
"""
from itertools import product, combinations
from math import comb
BLOCKS = ("000010100101011100101001", "000011100101010100101001")
checks = words = raw_steps = 0
for p,e,rmax in ((2,1,7),(2,2,5),(2,3,3),(3,1,5),(3,2,3),(5,1,3)):
    K=p**e
    for m in range(K):
        for bit in (0,1):
            n=(m+bit)%K
            for k in range(K):
                assert comb(n,k)%p == (comb(m,k)+(bit*comb(m,k-1) if k else 0))%p
                checks+=1
            assert all(comb(n,p**j)%p == (n//p**j)%p for j in range(e))
    for r in range(1,rmax+1):
        for bits in product((0,1),repeat=r):
            lev=[None]+[[int(all(t[i]>t[i+1] for i in range(k-1)) and all(bits[i] for i in t)) for t in product(range(r),repeat=k)] for k in range(1,K)]
            L=[0]*K
            stream=[]
            for k in range(1,K):
                L[k]=len(stream)
                stream.extend(lev[k])
            # True raw scanner through time 1+24*len(stream) (first left-sentinel update).
            res=0
            R=[0]
            for data in stream:
                for phase,value in enumerate(BLOCKS[data],1):
                    if phase==6: res=(res+int(value))%p
                R.append(res)
                raw_steps+=24
            raw_steps+=1
            A=[[1]*(r+1)]
            for k in range(1,K):
                A.append([(R[L[k]+z*r**(k-1)]-R[L[k]])%p for z in range(r+1)])
            for z in range(r):
                for k in range(1,K):
                    if k>=2:
                        block=lev[k][z*r**(k-1):(z+1)*r**(k-1)]
                        lower=lev[k-1][:z*r**(k-2)]
                        assert block==[bits[z]*v for v in lower]+[0]*(r**(k-1)-len(lower))
                    assert A[k][z+1]==(A[k][z]+bits[z]*A[k-1][z])%p
                    checks+=1
            m=[sum(p**j*A[p**j][z] for j in range(e)) for z in range(r+1)]
            assert m==[sum(bits[:z])%K for z in range(r+1)]
            words+=1
counts=[]
for n in range(1,6):
    intervals=list((i,j) for i in range(n) for j in range(i,n))
    total=0
    for k in range(len(intervals)+1):
        for subset in combinations(intervals,k):
            if all(not (a<=c<=d<=b or c<=a<=b<=d) for (a,b),(c,d) in combinations(subset,2)):
                total+=1
    assert total==comb(2*n+2,n+1)//(n+2)
    counts.append(total-1)
print(f"P884 rectangular: {words} words, {raw_steps} raw steps, {checks} residue/finite invariant checks PASS; nonempty interval-antichain counts {counts}")
