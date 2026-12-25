# Finite checks of first-valid randomized selector algebra and wrapper timing.
# Not a test of a generated machine table or a bounded arithmetic proof.
import itertools, random
R=random.Random(307)
checks=0
for p in (2,3):
    for N in range(1,8):
        for w in itertools.product((0,1),repeat=N):
            candidate=[[R.randrange(2) for _ in range(11)] for _ in w]
            exact=next((i for i,b in enumerate(w) if b),None)
            for _ in range(11):
                A=[]
                for i in range(N+1):
                    # p-1 powers detect nonzero in the prime field.
                    prod=1
                    for l in range(8):
                        value=sum(R.randrange(p)*x for x in w[:i])%p
                        prod=prod*(1-pow(value,p-1,p))%p
                    A.append((1-prod)%p)
                C=[b*(1-A[i])%p for i,b in enumerate(w)]
                Z=[sum(C[i]*candidate[i][j] for i in range(N))%p for j in range(11)]
                good=all(A[i]==int(any(w[:i])) for i in range(N+1))
                if good:
                    assert Z==([0]*11 if exact is None else candidate[exact])
                    assert A[-1]==int(exact is not None)
                if exact is None:assert A[-1]==0 and Z==[0]*11
                checks+=1
for H in range(1,85):
    z=[R.randrange(2) for _ in range(H)]
    for n in range(H+3):
        p=0; updates=1; parity=0;p=1 # left-sentinel update
        while p<=n and p<=H:
            parity^=z[p-1];p+=1;updates+=1
        if p==n+1:
            # move left off actual right wall, then left across every data bit
            p-=1;updates+=1
            while p>0:p-=1;updates+=1
            assert updates==2*(n+1)
            assert (n+2)**2-updates==n*n+2*n+2>=2
        else:
            assert n>H and p==H+1 and updates==H+1 and parity==sum(z)%2
            updates+=1 # next scanned data bit rejects
            assert updates<=(n+2)**2
        checks+=1
print('E307',checks)
