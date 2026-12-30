"""Actual source-class solver: radical-coset branching + affine hitting."""
from controls import *
def parity(x):return x.bit_count()&1
def solve_aff(rows,rhs,n):
    aug=[a|(b<<n) for a,b in zip(rows,rhs)]; piv=[];r=0
    for j in range(n):
        k=next((k for k in range(r,len(aug)) if aug[k]>>j&1),None)
        if k is None:continue
        aug[r],aug[k]=aug[k],aug[r]
        for i in range(len(aug)):
            if i!=r and aug[i]>>j&1:aug[i]^=aug[r]
        piv.append(j);r+=1
    if any((a&((1<<n)-1))==0 and a>>n for a in aug):return None
    x0=sum(((aug[i]>>n)&1)<<j for i,j in enumerate(piv))
    basis=[]
    for j in range(n):
        if j not in piv:basis.append((1<<j)^sum((1<<v) for i,v in enumerate(piv) if aug[i]>>j&1))
    return x0,basis
def independent(rows,n):
    basis=[]
    for a in rows:
        # incremental rank with full rectangular zero padding
        if rank(basis+[a]+[0]*(n-len(basis)-1))>len(basis):
            basis.append(a)
        if len(basis)==n:break
    return basis
def bits(x,n):return tuple((x>>i)&1 for i in range(n))
def qint(x,n,p,l):return qval(bits(x,n),p,l)
def polar_rows(n,p):
    return [sum(1<<j for i,j in p if i==k)+sum(1<<i for i,j in p if j==k) for k in range(n)]
def apply(x,basis,t):
    for j,b in enumerate(basis):
        if t>>j&1:x^=b
    return x
def clauses_ok(x,ors):return all(any(parity(x&mask)==b for mask,b in cl) for cl in ors)

branches=cosets=tapes=0
def solve(n,qs,aff,ors):
    global branches,cosets,tapes
    act=[]
    for p,l,b in qs:act+=independent(polar_rows(n,p),n)
    for av in product((0,1),repeat=len(act)):
        branches+=1
        sa=solve_aff([a for a,b in aff]+act,[b for a,b in aff]+list(av),n)
        if sa is None:continue
        x0,ker=sa
        # Each q is affine on this radical coset. Interpolate its linear part.
        rows=[];rhs=[]
        for p,l,b in qs:
            z=qint(x0,n,p,l)
            rows.append(sum((qint(x0^v,n,p,l)^z)<<j for j,v in enumerate(ker)))
            rhs.append(b^z)
        sb=solve_aff(rows,rhs,len(ker))
        if sb is None:continue
        y0,ker2=sb
        z0=apply(x0,ker,y0)
        basis2=[apply(0,ker,y) for y in ker2]
        cosets+=1
        if not basis2:
            tapes+=1
            if clauses_ok(z0,ors):return z0
            continue
        B=len(basis2); e=1<<(len(ors)+1)
        s=max(1,(B*e).bit_length());p=irreducible(s);q=1<<s
        for a,b in product(range(q),repeat=2):
            z=apply(z0,basis2,tape(a,b,B,p,s));tapes+=1
            if clauses_ok(z,ors):
                assert all(parity(z&A)==b for A,b in aff)
                assert all(qint(z,n,P,L)==b for P,L,b in qs)
                return z
    return None

instances=pos=neg=raw=0
for n in range(2,7):
    for tr in range(12):
        p=[p for p in combinations(range(n),2) if rng.randrange(3)==0]
        l=[i for i in range(n) if rng.randrange(3)==0]
        target=rng.randrange(2);qs=[(p,l,target)]
        aff=[(rng.randrange(1,1<<n),rng.randrange(2)) for _ in range(tr%3)]
        # literal disjunctions use single coordinates to match raw fixtures
        ors=[tuple((1<<rng.randrange(n),rng.randrange(2)) for _ in range(2)) for k in range(tr%3)]
        z=solve(n,qs,aff,ors)
        good=[x for x in range(1<<n) if all(parity(x&a)==b for a,b in aff) and qint(x,n,p,l)==target and clauses_ok(x,ors)]
        assert (z is None)==(not good)
        instances+=1
        rawors=[tuple((a.bit_length()-1,b) for a,b in cl) for cl in ors]
        if z is not None:
            F,W=make(n,bits(z,n),p,l,target,rawors,aff)
            assert val(F,W);pos+=1;raw+=1
        else:
            neg+=1
            for x in range(1<<n):
                F,W=make(n,bits(x,n),p,l,target,rawors,aff)
                assert not val(F,W);raw+=1
print("actual source rank-branch solver instances",instances,"SAT",pos,"UNSAT",neg)
print("enumerated active branches",branches,"remaining affine cosets",cosets,"paid small-bias candidate tapes",tapes)
print("historical raw Val checks of solved/negative cases",raw)
