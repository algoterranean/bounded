"""Actual raw small RSA-permutation relation: projected bit label,
local wrong-side PC proof search. Finite controls only, no security claim."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2953_C2960'/'R2953'))
import frontier as H
P,N,Q=H.P,H.N,H.Q
def bits(x,n):return tuple(bool(x>>i&1) for i in range(n))
# Exact bounded local NP pair at fixed tiny public modulus/ciphertext.
# Label b=x0 is checked against actual modulo-power semantics.
def raw_relation(m,e,y):
    n=m.bit_length();A=[]
    for x in range(2**n):
        z=bits(x,n)
        if x>=m or pow(x,e,m)!=y:
            A.append([(i,not b) for i,b in enumerate(z)])
    # fresh label bit n literally equals low plaintext bit 0.
    A += [[(n,False),(0,True)],[(n,True),(0,False)]]
    return A,n
def pc_side(A,n,b,D):
    C=H.restrict(A,{n:b})
    ax=list(map(P.clausepoly,C))+[P.var(i)^P.mul(P.var(i),i) for i in range(n)]
    yes,proof,piv=H.local_search(ax,list(range(n)),D)
    assert all(H.D.deg(x[-1])<=D for x in proof)
    return yes,len(proof)
checks=rows=qchecks=cases=0
for m,e in ((15,3),(21,5)):
    # tiny products of primes, exponent chosen coprime to phi.
    assert sorted(pow(x,e,m) for x in range(m))==list(range(m))
    for y in range(m):
        A,n=raw_relation(m,e,y);F=N.encode_formula(A)
        witnesses=[w for w in product((False,True),repeat=n+1) if N.raw_verify(F,w)]
        assert len(witnesses)==1;w=witnesses[0]
        dec=[]
        for b in (False,True):
            ref,cnt=pc_side(A,n,b,n);dec.append(ref);rows+=cnt
            assert ref==(b!=w[n]);checks+=1
        assert dec[0]==w[n] and sum(dec)==1
        # The separator returns true iff the false branch refutes.
        if y==1:
            code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
            q,tab=N.parse(code,5);M=N.Machine(F,5,q,lambda s,a,b:tab[N.scan_index(s,a,b)])
            hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
            rec=Q.build(code,F,hist,1,w)
            assert Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark(()),rec,(q,tab));qchecks+=1
        cases+=1
    print('tiny modulus/exponent',m,e,'all image keys',m,'degree cap',m.bit_length())
print('new local degree side checks',checks,'actual proof records',rows,'actual unique-label raw cases',cases,'actual Q',qchecks)
