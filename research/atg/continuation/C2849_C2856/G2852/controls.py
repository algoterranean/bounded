"""Actual #SAT information forced in a short native EF proof's first sum-check message."""
from pathlib import Path
import itertools,sys,random
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538'),str(base/'C2009_C2016/G2012')]
import native_prefix as R
import ef_signed as E
import outer as V
def raw(rows):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def cnf(rows,x):return all(any(bool(x[abs(l)-1])==(l>0) for l in c) for c in rows)
def arith(rows,x,q):
    a=1
    for c in rows:
        b=1
        for l in c:b=b*(1-x[l-1] if l>0 else x[-l-1])%q
        a=a*(1-b)%q
    return a
def partial(rows,prefix,z,remaining,q):
    return sum(arith(rows,tuple(prefix)+(z,)+b,q) for b in itertools.product((0,1),repeat=remaining))%q
proofs=vals=firsts=tail=0
for F in [
    [(1,2,3)],
    [(1,2,3),(-1,-2,-3)],
    [(1,2,3),(1,-2,3),(-1,2,-3)],
    list(itertools.product((1,-1),(2,-2),(3,-3))),
]:
    n=3;t=1;u=n+2;v=n+3;N=n+3
    orig=[tuple(sorted((abs(l)+1 if l>0 else -(abs(l)+1)) for l in c)) for c in F]
    gad=[tuple(sorted((t*s,u*a,v*b))) for s,a,b in itertools.product((1,-1),repeat=3)]
    rows=orig+gad
    p=R.ER(rows,N)
    for s in (1,-1):
        for a in (1,-1):
            p.rup(tuple(sorted((s*t,a*u))))
        p.rup((s*t,))
    p.rup(())
    rec,end=R.expand(p,p.idx[()]);er=R.encode_proof(rec,end);fraw=raw(rows)
    assert R.check_er_native(fraw,er)
    ef=E.convert(fraw,er);assert E.check_ef(fraw,ef);assert not E.check_ef(fraw,ef[:-1])
    proofs+=1
    count=sum(cnf(F,x) for x in itertools.product((0,1),repeat=n))
    for x in itertools.product((0,1),repeat=N):
        assert V.val(fraw,V.mark(x))==False
        assert arith(rows,x,17)==0
        vals+=1
    # All points including nilpotents: first t coefficient is 4*#SAT, exactly.
    for q in (17,31,9,25,32,64):
        for z in range(q):
            f=partial(rows,(),z,N-1,q)
            assert f==4*count*z*(1-z)%q
            firsts+=1
    # Order original F bits first, gadget bits last. First n partial sums zero
    # even on arbitrary non-Boolean field prefixes; then only <=3 Boolean bits
    # remain and can sum explicitly.
    order=[*range(2,n+2),t,u,v]
    inv={j:i+1 for i,j in enumerate(order)}
    reord=[tuple((inv[abs(l)] if l>0 else -inv[abs(l)]) for l in c) for c in rows]
    rng=random.Random(count+2852)
    for i in range(n):
        for _ in range(12):
            prefix=[rng.randrange(17) for _ in range(i)]
            for z in range(17):
                assert partial(reord,prefix,z,N-i-1,17)==0;tail+=1
    print('actual strictly 3-distinct CNF','count',count,'raw',len(fraw),'ER',len(er),'EF',len(ef),'records',len(rec))
print('native proof/Val and first coefficients',proofs,vals,firsts,'gadget-last zero prefix controls',tail)
# Exact false-residual game controls: n=2, arbitrary polynomials degree2 over F5;
# true P(X,Y)=cX(1-X)Y-independent. At first polynomial wrong, every second
# response passing sum consistency is tried separately per challenge to maximize acceptance.
q=5;polys=list(itertools.product(range(q),repeat=3))
def evalp(c,z):return sum(a*z**i for i,a in enumerate(c))%q
for c in range(q):
    Q=(0,2*c%q,-2*c%q)
    worst=0
    for fake in polys:
        if fake==Q or (evalp(fake,0)+evalp(fake,1))%q:continue
        won=0
        for a in range(q):
            target=evalp(fake,a)
            real=c*a*(1-a)%q
            mx=max(sum(evalp(g,z)==real for z in range(q)) for g in polys if (evalp(g,0)+evalp(g,1))%q==target)
            won+=mx
        # Bound (d1+d2)/p=4/5, exact counts.
        assert won<=4*q
        worst=max(worst,won)
    print('wrong first message adaptive best acceptance count',c,worst,'of',q*q)
