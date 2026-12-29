from syndrome_er import *
from random import Random
rng=Random(2123)
for n,C in [(2,[[(1,0)],[(2,0)],[(3,1)]]),(8,[[(1<<i,0)] for i in range(8)]+[[(255,1)]])]:
 for truth in [False,True]:
    C[-1]=[(C[-1][0][0],int(not truth))]
    z,w,A,r,st=proof_solver(n,C);assert z==('yes' if truth else 'no')
    print('defect fixture',n,truth,len(A.P.lines),st)
cnt={'yes':0,'no':0,'unknown':0};R=0
for k in range(100):
 n=rng.randrange(1,6);C=[[(rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(1,7))]
 truth=any(all(any((x&v).bit_count()%2==b for v,b in c) for c in C) for x in range(1<<n))
 z,w,A,r,st=proof_solver(n,C)
 assert z=='unknown' or z==('yes' if truth else 'no'),(n,C,z,truth)
 if z=='yes':
    F=N.encode_formula(tuple(tuple((abs(l)-1,int(l>0)) for l in sorted(c)) for c in A.base))
    assert N.raw_verify(F,w)
 cnt[z]+=1;R+=len(A.P.lines)
print('random exact syndrome ER/raw witness',cnt,'rows',R)
# Paid raw-width, no affine metadata. Canonical gate prefix can be identified
# by checking the complete actual raw clause sequence.
for n,C in [(3,[[(3,0)],[(5,0)],[(6,1)]]),(5,[[(31,1),(22,0)],[(9,1)]])]:
 A=ER(n,C);r=recognize(A.base,A.initial_width)
 assert r is not None
 m,D,B=r;assert B.base==A.base
 z,w,Q,k,st=proof_solver(m,D,A=B)
 truth=any(all(any((x&v).bit_count()%2==b for v,b in c) for c in C) for x in range(1<<n))
 assert z==('yes' if truth else 'no')
 print('raw-only recognized syndrome shell',n,A.initial_width,z,len(Q.P.lines),st)
 corrupt=list(A.base);corrupt[0]=frozenset((A.initial_width+1,))
 assert recognize(corrupt,A.initial_width) is None
