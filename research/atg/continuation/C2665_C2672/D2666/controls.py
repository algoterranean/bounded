from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2657_C2664'/'D2658'),str(base/'C2641_C2648'/'D2642'),str(base/'C2633_C2640'/'D2634')]
from sparse_compiler import normalized_runs,one_runs
from arith_compiler import *
from random import Random
rng=Random(2666)
digits_checked=0;runs_checked=0;sampled=0
for N,k in [(4,1),(8,1),(16,1),(32,1),(64,1),(8,2),(16,2)]:
    G=N**k; M=N*G; ell=M.bit_length()-1
    # Literal standard evaluation of actual bounded notation:
    # stage from 0; cap 2^(N*j); multiplier from smash(n,1)=2^N.
    y=0
    for j in range(1,G+1):
        y=(y<<N)+1
        assert y<=1<<(N*j)
    assert y.bit_length()<=M
    assert y==sum(1<<(N*i) for i in range(G))
    # Multiply by arbitrary odd short denominators; inspect actual
    # radix digit and final numerator one-run structure.
    for D in [1,3]+[rng.randrange(1,1<<(N-1))|1 for _ in range(8)]:
        P=D*y
        assert len(one_runs(P))>=G
        assert len(one_runs(P))==G*len(one_runs(D))
        runs_checked+=1
        for i in range(G):
            d=(P>>(N*i))&((1<<N)-1)
            assert d==D and d&1 and d <1<<(N-1)
            digits_checked+=1
    # Actual tiny circuit on low log N address bits. Inputs above
    # ell unused; lower address bits all zero iff divisible by N.
    d=DAG(N);z,o=const_pair(d)
    out=o
    for b in range(N.bit_length()-1):out=d.band(out,d.neg(b))
    out=d.band(out,o)
    assert reference_table(d,ell)==y
    if len(d.rows)+2<=G:
        c=pad(d.clone(),out,G)
        for j in [0,1,N-1,N,N+1,M-1,*[rng.randrange(M) for _ in range(12)]]:
            assert physical(N,G,c,j)==(j%N==0)
            sampled+=1
        print('same paid actual native reply',N,k,'gates compact',len(d.rows),'G',G,flush=True)
    else:
        print('small calibration only',N,k,'compact',len(d.rows),'G',G,flush=True)
print('isolated scaled digits',digits_checked,'run controls',runs_checked,'padded physical sampled rows',sampled,flush=True)
rep_cases=rep_physical=0
for N,k in [(8,2),(16,2),(32,2)]:
    G=N**k;M=N*G;ell=M.bit_length()-1;q=N.bit_length()-1
    for _ in range(3):
        v=rng.getrandbits(N);y=0
        for j in range(1,G+1):
            y=(y<<N)+v
            assert y<=1<<(N*j)
        d=DAG(N);out=correction(d,q,q,min(1,q),0,v)
        assert reference_table(d,ell)==y
        assert len(d.rows)+2<=G
        c=pad(d.clone(),out,G)
        pts=[0,1,N-1,N,N+1,M-1,*[rng.randrange(M) for _ in range(6)]]
        for j in pts:
            assert physical(N,G,c,j)==(v>>(j%N))&1
            rep_physical+=1
        rep_cases+=1
print('arbitrary repeated block forms',rep_cases,'same-G sampled physical rows',rep_physical)
