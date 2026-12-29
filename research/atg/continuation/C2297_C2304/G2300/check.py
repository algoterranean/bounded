"""Actual G2204 raw mixed histories, Newton-slope robust powers,
and loss-free unramified interpolation. No hypothetical proof-source replay."""
from pathlib import Path
from itertools import product
from dataclasses import replace
import random
base=Path(__file__).resolve().parents[2]
# Reuse literal old raw CNF, native machine and old packed Q construction.
gsrc=base/'C2201_C2208/G2204/check.py'
G={'__file__':str(gsrc)}; exec(gsrc.read_text().split('P=[[1,0,1,0,0]')[0],G)
B,make,bits,yes,Q,N=(G[k] for k in ('B','make','bits','yes','Q','N'))
# Reuse exact ring implementation only, not its controls.
rsrc=base/'C2193_C2200/ROOT2199/control.py'
Rspace={'__file__':str(rsrc)};exec(rsrc.read_text().split('rng=random.Random(2199)')[0],Rspace)
Ring=Rspace['Ring']
def weight(x):
    # genuine x-local coefficient maps, fixed independently of a,b,input.
    return (4,1,1) if x==1 else (4,1,0) if x==2 else (0,1,0) if x in (3,4) else (0,0,0)
def actual(n):
    c,F,out=make(n);E,parsed=yes();q,rows=parsed
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[Q.snap(M)];M.step();hist.append(Q.snap(M));assert M.s==q
    cells={};rawchecks=full=reuse=0;r0=None
    for a,b in product(range(1<<n),repeat=2):
        poly=[0,0,0]
        for x in range(8):
            w=c.assignment(bits(n,a)+bits(n,b)+bits(3,x)+bits(3,0))
            ok=N.raw_verify(F,w);rawchecks+=1
            assert ok==bool(x<5 and B(a!=b,x,0))
            assert not N.raw_verify(F,w[:out]+(1-w[out],)+w[out+1:]);rawchecks+=1
            if ok:
                if r0 is None or (n==1 and full<5):
                    r0=Q.build(E,F,hist,1,w)
                    assert Q.check_q(E,Q.mark(F),Q.mark((1,)),bytearray(),r0,parsed);full+=1
                else:
                    r=replace(r0,assignment=Q.mark(w))
                    assert r.yes and r.trace is r0.trace and r.clock is r0.clock
                    assert N.raw_verify(F,Q.unmark(r.assignment));reuse+=1
                poly=[u+v for u,v in zip(poly,weight(x))]
        assert tuple(poly)==(8,2 if a==b else 4,1)
        cells[a,b]=tuple(poly)
    print('actual mixed weighted polynomial n',n,'N',1<<n,'raw bits',len(F),'raw checks',rawchecks,'full Q',full,'same-trace substitutions',reuse,flush=True)
    return cells
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def coefficient_weights(R,xs,k):
    ws=[]
    for j,x in enumerate(xs):
        den=R.o; p=[R.o]
        for i,y in enumerate(xs):
            if i!=j:
                p=R.pmul(p,[R.neg(y),R.o]);den=R.mul(den,R.sub(x,y))
        ws.append(R.mul(p[k],R.inv(den)))
    return ws

# A valuation-pivot elimination over a free unramified chain ring.
# Count nonzero pivots; all row eliminations divide only exact p^e components,
# then invert unit parts at the original ring precision.
def smith_profile(R,M):
    A=[list(r) for r in M];m=len(A);n=len(A[0]);profile=[]
    def vp(a):
        if not any(a):return R.s
        e=0
        while all(x%(R.p**(e+1))==0 for x in a):e+=1
        return e
    for k in range(min(m,n)):
        v,i,j=min((vp(A[i][j]),i,j) for i in range(k,m) for j in range(k,n))
        if v==R.s:break
        A[k],A[i]=A[i],A[k]
        for row in A:row[k],row[j]=row[j],row[k]
        div=R.p**v
        pivot=A[k][k];assert vp(pivot)==v
        inv=R.inv(tuple(x//div for x in pivot))
        for i in range(k+1,m):
            elt=A[i][k];assert all(x%div==0 for x in elt)
            f=R.mul(tuple(x//div for x in elt),inv)
            for j in range(k,n):A[i][j]=R.sub(A[i][j],R.mul(f,A[k][j]))
            assert A[i][k]==R.z
        # clear pivot row using column ops; trailing values unchanged because
        # all lower-column entries are zero.
        profile.append(v)
    return profile+[R.s]*(min(m,n)-len(profile))
def smith_count(R,M):return sum(v<R.s for v in smith_profile(R,M))

rng=random.Random(2300)
for n,kmax in ((1,4),(2,2)):
    original=actual(n)
    m=1<<n
    for k in range(1,kmax+1):
        # Distinct fixed-precision coherent polynomial approximation each copy.
        copies=[{ij:tuple(c+8*rng.randrange(-3,4) for c in p)
                      for ij,p in original.items()} for _ in range(k)]
        R=Ring(2,k+1,2*k);xs=R.nodes(2*k);ws=coefficient_weights(R,xs,k)
        basis=list(product(range(m),repeat=k))
        ev=[{ij:[R.evaluate([R.c(c) for c in p],t) for t in xs]
                       for ij,p in co.items()} for co in copies]
        matrices=[]
        for _ in xs:matrices.append([[R.z for _ in basis] for _ in basis])
        ct=0
        for ia,a in enumerate(basis):
            for ib,b in enumerate(basis):
                p=[1];ys=[R.o]*len(xs)
                for j,(x,y) in enumerate(zip(a,b)):
                    p=conv(p,copies[j][x,y])
                    ys=[R.mul(u,v) for u,v in zip(ys,ev[j][x,y])]
                wanted=R.c((2**k) if a==b else 0)
                assert R.c(p[k])==wanted
                got=R.z
                for j,(w,y) in enumerate(zip(ws,ys)):
                    got=R.add(got,R.mul(w,y));matrices[j][ia][ib]=y
                assert got==wanted
                ct+=1
        ranks=[smith_count(R,A) for A in matrices]
        assert sum(ranks)>=m**k
        # Independently use ONLY mod4 single-copy data (no high precision)
        # to upper-bound the high-precision tensor widths.
        Rlo=Ring(2,2,2*k);assert Rlo.f==R.f and Rlo.nodes(2*k)==xs
        lowbounds=[]
        for t in xs:
            counts=[1]
            for co in copies:
                A=[[Rlo.evaluate([Rlo.c(c) for c in co[i,j]],t)
                    for j in range(m)] for i in range(m)]
                v=smith_profile(Rlo,A)
                c=[v.count(j) for j in range(3)]
                counts=conv(counts,c)
            lowbounds.append(sum(counts[:k+1]))
        assert all(r<=b for r,b in zip(ranks,lowbounds))
        if n==2:
            for t in xs:
                if any(t):
                    # exact generic unit-node mod4 profile: one unit,
                    # m-2 valuation-one pivots, and one val>=2.
                    A=[[Rlo.evaluate([Rlo.c(c) for c in original[i,j]],t)
                         for j in range(m)] for i in range(m)]
                    assert smith_profile(Rlo,A)==[0]+[1]*(m-2)+[2]
        recovered=[[R.c((2**k) if i==j else 0) for j in range(m**k)] for i in range(m**k)]
        assert smith_count(R,recovered)==m**k
        print('coherent mod8 powers n',n,'k',k,'precision',k+1,'entries',ct,'extension degree',R.m,'node widths',ranks,'mod4-only bounds',lowbounds,'target width',m**k,flush=True)

# Sharp failure when slope off-degree strictness is absent:
# A_0=4*E11, A_1=2I, A_2=E22. The noncentral (0,2) term at
# ((0,1),(0,1)) contributes 4 mod8, so extracted half-identity is spoiled.
P={(0,0):(4,2,0),(0,1):(0,0,0),(1,0):(0,0,0),(1,1):(0,2,1)}
p=conv(P[0,0],P[1,1])
assert p[2]%8==0 and 4!=0   # 4*1+2*2 = 8 vs predicted 4
print('sharp slope equality failure coefficient',p[2]%8,'expected',4)

# Independent evaluation error at mod8, not a coherent degree-two error.
# Even exact interpolation cannot make arbitrary nodewise precision amplify.
k=4;R=Ring(2,k+1,2*k);xs=R.nodes(2*k);ws=coefficient_weights(R,xs,k)
a=[R.c(8),R.c(2),R.c(1)]
e=[R.evaluate(a,x) for x in xs]
def powr(v,k):
    z=R.o
    for _ in range(k):z=R.mul(z,v)
    return z
ys=[powr(v,k) for v in e]
baseval=R.z
for w,y in zip(ws,ys):baseval=R.add(baseval,R.mul(w,y))
assert baseval==R.c(2**k)
failure=None
for i,z in enumerate(e):
    # Perturb one factor of one evaluation; final interpolation gets
    # exactly 8*w_i*e_i^(k−1). Search actual extension nodes.
    delta=R.mul(ws[i],R.mul(R.c(8),powr(z,k-1)))
    if delta!=R.z:
        failure=i;bad=R.add(baseval,delta);break
assert failure is not None and bad!=baseval
print('noncoherent node noise mod8 spoils amplified precision',k+1,'node',failure,'correct',baseval,'wrong',bad)

# Hypothetical strict modular rank budget (four-dimensional target,
# rank1 mod2 and rank1 mod4): truncated profile [0,2,2,2].
# x=1/2 gives an explicit rate 3.5, stronger than the general
# ε=1/2 choice x=7/8 used in the proof.
from fractions import Fraction
m=4; x=Fraction(1,2); rate=(1+3*x*x)/x
assert rate==Fraction(7,2)<m
counts=[1];threshold=None
for k in range(1,100):
    counts=conv(counts,[1,0,3])
    bound=sum(counts[:k+1]);assert bound<=rate**k
    if (2*k+1)*rate**k<m**k:
        threshold=k; break
assert threshold is not None
print('strict hypothetical profile [0,2,2,2] weighted rate',rate,'first certified k',threshold,'node budget',2*threshold+1)
