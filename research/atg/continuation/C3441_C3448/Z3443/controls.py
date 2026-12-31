"""Actual original W_e grammar-exact width and sealed query initialization."""
from pathlib import Path
from itertools import product
from random import Random
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
rng=Random(3443)
cases=zero=bits=rows=elapsed=post=width_rejects=rounds=round_elapsed=0
for q in (1,2,3):
    E=N.serialize([N.Row(q,tuple(w)+(1,)*6) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);K.START=I.START;T=Rect(K,I)
    fixtures=[]
    for cap in range(12):
        O=tuple(rng.randrange(2) for _ in range(cap+1))
        C=[[(cap,bool(O[cap]))]]
        for _ in range(2+rng.randrange(3)):
            j=rng.randrange(cap+1)
            C.append([(j,bool(O[j]))]+[(rng.randrange(cap+1),bool(rng.randrange(2))) for _ in range(rng.randrange(4))])
        F=N.encode_formula(C);assert N.raw_verify(F,O)
        assert not N.raw_verify(F,O[:-1]) and not N.raw_verify(F,O+(0,))
        width_rejects+=2
        fixtures.append((F,cap+1,O))
    for C in ([],[[]],[[],[]]):
        F=N.encode_formula(C);assert N.raw_verify(F,())==(not C)
        fixtures.append((F,0,None))
    for F,mx,O in fixtures:
        n=len(F);m=n//3;assert n==3*m
        B=1+(m+1)*(m+4);Tpay=B+3*n+4+2*m+n+10
        assert mx+2+n<=Tpay
        M=N.Machine(F,2,T.q,T.decode_literal)
        while M.s!=10 and M.t<B:M.step()
        assert M.s==10 and M.t<=B
        t0=M.t
        while M.s!=13 and M.t<Tpay:M.step()
        assert M.s==13 and M.t==t0+3*n+4 and M.t<=Tpay
        base=mx+2;end=base+n
        expected={0:2,**{p:1 for p in range(1,mx+1)},mx+1:2,
                  **{base+i:1 for i,b in enumerate(F) if b},end:2}
        assert {p:x for p,x in M.tapes[1].items()if x}==expected
        assert not any(M.tapes[0].values()) and not M.out
        assert M.head==[0,mx+1] and M.h==n+1
        # Actual next-row selected reads from physical frame.
        a=N.read_input(F,M.h);w=tuple(t.get(h,0)for t,h in zip(M.tapes,M.head))
        assert a==3 and w==(0,2)
        assert T.decode_literal(13,a,w)==T.decode_literal(13,3,(0,2))
        assert [M.tapes[1].get(base+i,0) for i in range(n)]==list(F)
        assert all(M.tapes[1].get(p,0)==0 for p in range(end+1,Tpay+1))
        # Readback is a *marked* numeric word, independent of metadata.
        decode=lambda: (1<<n)|sum((M.tapes[1].get(base+i,0)==1)<<i for i in range(n))
        assert decode()==((1<<n)|sum(b<<i for i,b in enumerate(F)))
        if O is not None:
            assert len(O)==mx
            t13=M.t
            while M.s!=28 and M.t<Tpay:M.step()
            assert M.s==28 and M.t==t13+2*mx+n+4
            assert M.head==[2,base+n] and M.h==n+1 and not M.out
            assert M.tapes[0].get(0,0)==2 and M.tapes[0].get(1,0)==1
            assert M.tapes[1].get(1,0)==0 and M.tapes[1].get(mx+1,0)==2
            assert M.tapes[1].get(base+n,0)==2
            assert decode()==((1<<n)|sum(b<<i for i,b in enumerate(F)))
            rounds+=1;round_elapsed+=M.t-t13
            cases+=1
        else:zero+=1
        bits+=n;rows+=1;elapsed+=M.t;post+=M.t-t0
print('actual grammar-exact sealed query fixtures',cases,'zero-name',zero,
      'copied payload bits',bits,'state13 actual reads',rows,'wrong width Val rejects',width_rejects,
      'elapsed physical steps',elapsed,'post-width physical steps',post,'state28 readbacks',rounds,'round elapsed',round_elapsed)
