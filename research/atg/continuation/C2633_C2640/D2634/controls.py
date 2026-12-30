from compiler import *
from random import Random
rng=Random(2634)
checks=0;count=0
for ell in range(1,7):
    N=max(ell,8)
    for q in range(1,ell+1):
        for b in range(min(q,3)+1):
            G=correction_bound(ell,q,b)+3 # odd buffer, actual fixed gate budget
            for _ in range(2):
                block=rng.randrange(1<<(ell-q))
                pattern=rng.getrandbits(1<<q)
                d=DAG(N);out=correction(d,ell,q,b,block,pattern)
                expected=pattern<<(block*(1<<q))
                assert reference_table(d,ell)==expected
                code=pad(d,out,G)
                assert code.bit_length()<=2*G*(N+G).bit_length()
                for x in range(1<<ell):
                    assert physical(N,G,code,x)==((expected>>x)&1)
                    checks+=1
                count+=1
print("compiled aligned-block patterns",count,"physical row checks",checks)
# Reached-history-dependent proposals: high dense baseline ones; each
# next block and its pattern read actual previous packed code. Retain
# the compact DAG (not padded) so each successive edit pays only its cost.
N=8;ell=6;q=3;b=1;r=4
B=correction_bound(ell,q,b)
G=3+r*(B+4)+2
d=DAG(N);_,out=d.consts()
# consts generated zero last; make last wire ONE (one extra NOT).
out=d.neg(d.n+len(d.rows)-1);G+=1
expected=(1<<(1<<ell))-1
prev=pad(d.clone(),out,G)
for j in range(r):
    block=(prev^(prev>>19))%(1<<(ell-q))
    pattern=(prev^(prev>>7)^(1<<j))&((1<<(1<<q))-1)
    d,out,prev=adaptive_inverse(d,out,ell,q,b,block,pattern,G)
    expected^=pattern<<(block*(1<<q))
    assert reference_table(d,ell)==expected
    for x in range(1<<ell):
        assert physical(N,G,prev,x)==((expected>>x)&1)
        checks+=1
print("adaptive actual-code-dependent rounds",r,"paid gate cap",G,"compact gates",len(d.rows),"total physical row checks",checks)
# Compression calibration (arithmetic only): at growing q, the
# block length can exceed the gate budget, demonstrating dense sharing.
for q in [8,12,16,20,24,32,40]:
    b=(q//2).bit_length()-1;ell=q+3;cost=correction_bound(ell,q,b)
    print("q",q,"b",b,"block bits",1<<q,"exact NAND cost",cost)
