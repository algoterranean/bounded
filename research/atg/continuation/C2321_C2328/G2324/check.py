from pathlib import Path
from itertools import product,combinations
from math import comb
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def machine(bits,yes):
    q=len(bits);rows=[]
    for i,b in enumerate(bits):
        dest=i+1 if i+1<q else q if yes else q+1
        row=N.Row(dest,(b+1,0,0,0,0,1,2,1,1,1,1))
        rows.extend([row]*972)
    E=N.serialize(rows,q,5);ep=N.parse(E,5);assert ep==(q,tuple(rows)) or ep==(q,rows)
    return E,ep
def packet(E,ep,F,u,w=None):
    q,rows=ep;raw=Q.unmark(F)
    M=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[P.snap(M)]
    while M.s<q:M.step();hist.append(P.snap(M))
    return Q.packet(P.build(E,raw,hist,len(Q.unmark(u)),w))
def obs(E,F,z):
    q=E.index(0);n=len(Q.unmark(F));fields=Q.fields(z);T=Q.unpackint(fields[0]);trace=fields[2]
    assert T==q
    row=q+2+n+2+15*(T+1)
    off=(q+2)*N.width(q)+T*row+q+2+n+2+5*(T+1)
    symbols=[P.val(trace[off+2*i:off+2*i+2]) for i in range(q)]
    assert all(x in (1,2) for x in symbols)
    return tuple(x-1 for x in symbols)
def rawF(m,d):return Q.mark(N.encode_formula(tuple(((i,1),) for i in range(d))+(((m-1,0),(m-1,1)),)))
def low(m,d):
    for k in range(min(m,d)+1):
        for R in combinations(range(m),k):yield tuple(int(i in R) for i in range(m))
def find(F,m,d):
    calls=0
    for z in low(m,d):
        calls+=1
        if Q.val(F,Q.mark(z)):return z,calls
    return None,calls
packets=qbits=raw_checks=hit_checks=0
for m,d in ((4,1),(6,2),(8,3)):
    F=rawF(m,d);bits=(1,)*d+tuple(i%2 for i in range(m-d));u=Q.mark((1,)*3)
    E,ep=machine(bits,False);z=packet(E,ep,F,u);qbits+=len(z);packets+=1
    initial=Q.mark((0,)*m);actual=obs(E,F,z)
    assert actual==bits and Q.qcheck(E,u,F,initial,z,ep)
    assert Q.val(F,Q.mark(actual)) and not Q.qcheck(E,u,F,Q.mark(actual),z,ep)
    for x in product((0,1),repeat=m):
        assert Q.val(F,Q.mark(x))==int(all(x[:d]));raw_checks+=1
    found,calls=find(F,m,d);assert found is not None and calls==sum(comb(m,k) for k in range(d))+1
    hit_checks+=calls
    E2,ep2=machine(bits,True);z2=packet(E2,ep2,F,u,found);qbits+=len(z2);packets+=1
    assert Q.qcheck(E2,u,F,initial,z2,ep2) and Q.qcheck(E2,u,F,Q.mark(actual),z2,ep2)
    # The same actual physical observer, full forced key.
    F2=rawF(m,m);E3,ep3=machine((1,)*m,False);z3=packet(E3,ep3,F2,u);qbits+=len(z3);packets+=1
    assert Q.qcheck(E3,u,F2,initial,z3,ep3) and not Q.qcheck(E3,u,F2,Q.mark(obs(E3,F2,z3)),z3,ep3)
    no,calls2=find(F2,m,m-1);assert no is None and calls2==2**m-1
    good,calls3=find(F2,m,m);assert good==(1,)*m and calls3==2**m
    hit_checks+=calls2+calls3
    print('actual NO→same-raw upgrade m',m,'grade',d,'actual observation',actual,'selective calls',calls,'full forced low-grade misses',calls2,flush=True)
print('actual packed Q packets',packets,'bits',qbits,'raw cube verification',raw_checks,'candidate calls',hit_checks,flush=True)
# Exact multiblock degree interpolation, signed Möbius on Boolean support.
rng=random.Random(2324);distinct=mobius=hit=0
blocks=(3,4);grades=(1,2);m=sum(blocks)
allowed=[tuple(i for i,b in enumerate(z) if b) for z in product((0,1),repeat=m) if sum(z[:3])<=1 and sum(z[3:])<=2]
allowed=set(allowed);assert len(allowed)==(1+3)*(1+4+6)
for p in (2,3,5,7):
    for _ in range(20):
        coeff={S:rng.randrange(p) for S in allowed}
        def ev(R):return sum(x for S,x in coeff.items() if set(S)<=set(R))%p
        for S in allowed:
            got=sum((-1)**(len(S)-len(T))*ev(T) for d in range(len(S)+1) for T in combinations(S,d))%p
            assert got==coeff[S];mobius+=1
        assert bool(any(coeff.values()))==any(ev(R) for R in allowed);hit+=1
        # Nonzero degree ≤3 has support at least 2^(m-3).
        supp=sum(ev(tuple(i for i,b in enumerate(z) if b))!=0 for z in product((0,1),repeat=m))
        assert not any(coeff.values()) or supp>=2**(m-3);distinct+=1
print('multiblock exact Möbius coefficient checks',mobius,'nonzero hitting tests',hit,'support-mass controls',distinct,'support-set size',len(allowed))
