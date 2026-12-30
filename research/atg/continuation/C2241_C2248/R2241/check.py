from pathlib import Path
from itertools import product
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2233_C2240/G2236/check.py';env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2236)')[0],env)
Q,N,Circuit,bits,yes,packet,rank=(env[k] for k in ('Q','N','Circuit','bits','yes','packet','rank'))

def spaces(p,j):
    vectors=list(product(range(p),repeat=j));zero=(0,)*j
    S0=frozenset([zero]);seen={S0};todo=[S0]
    while todo:
        S=todo.pop()
        for v in vectors:
            if v in S:continue
            T=frozenset(tuple((a+c*b)%p for a,b in zip(u,v)) for c in range(p) for u in S)
            if T not in seen:seen.add(T);todo.append(T)
    return sorted(seen,key=lambda S:(len(S),tuple(sorted(S))))
def dim(S,p):
    r=0;v=1
    while v<len(S):v*=p;r+=1
    assert v==len(S)
    return r

def rank_mod(A,p):
    A=[list(map(lambda x:x%p,row)) for row in A];i=0
    for k in range(len(A[0])):
        j=next((j for j in range(i,len(A)) if A[j][k]),None)
        if j is None:continue
        A[i],A[j]=A[j],A[i];z=pow(A[i][k],-1,p)
        A[i]=[(a*z)%p for a in A[i]]
        for j in range(i+1,len(A)):
            c=A[j][k]
            if c:A[j]=[(a-c*b)%p for a,b in zip(A[j],A[i])]
        i+=1
    return i
stats=dict(lattices=0,cells=0,precision_cells=0,other_prime=0)
for p,j in [(2,0),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(5,1),(5,2),(5,3)]:
    S=spaces(p,j);n=len(S);ds=[dim(A,p) for A in S]
    mu=[(-1)**d*p**(d*(d-1)//2) for d in ds]
    Z=[[int(T<=A) for T in S] for A in S]
    assert all(Z[i][i]==1 and not any(Z[i][i+1:]) for i in range(n))
    D=[[int(len(A&B)==1) for B in S] for A in S]
    # Exact integer incidence factorization and each prime-power truncation.
    for i in range(n):
        for k in range(n):
            z=sum(mu[a] for a in range(n) if Z[i][a] and Z[k][a])
            assert z==D[i][k];stats['cells']+=1
    # Unimodular left/right elimination, proves exact diagonal profile.
    B=[row.copy() for row in D]
    for i in range(n):
        for a in range(i):
            if Z[i][a]:B[i]=[x-y for x,y in zip(B[i],B[a])]
    for i in range(n):
        for a in range(i):
            if Z[i][a]:
                for r in range(n):B[r][i]-=B[r][a]
    assert B==[[mu[i] if i==k else 0 for k in range(n)] for i in range(n)]
    fieldrank=1+(p**j-1)//(p-1)
    assert rank_mod(D,p)==fieldrank
    other=3 if p==2 else 2
    assert rank_mod(D,other)==n;stats['other_prime']+=1
    for s in (1,2,3,4):
        active=[i for i,d in enumerate(ds) if d*(d-1)//2<s]
        for i in range(n):
            for k in range(n):
                z=sum(mu[a] for a in active if Z[i][a] and Z[k][a])
                assert z%p**s==D[i][k];stats['precision_cells']+=1
        assert len(active)==sum(x%p**s!=0 for x in mu)
    print('subspace disjointness p,j,all,field rank,prime-power widths',p,j,n,fieldrank,
        [sum(x%p**s!=0 for x in mu) for s in (1,2,3,4)])
    stats['lattices']+=1
print('exact fixed-field lattice controls',stats)

# Actual historical fixed raw rank flag with active slots. Inactive zero
# vectors leave the pivot basis unchanged. Actual inputs are literal vector
# bits and active flags, not helper-rank output supplied as a gate oracle.
m=4;rslots=2;cslots=2;slots=rslots+cslots
c=Circuit(slots*(m+1));zero=c.gate((),lambda:0);one=c.gate((),lambda:1)
def band(a,b):return c.gate((a,b),lambda x,y:x&y)
def bor(a,b):return c.gate((a,b),lambda x,y:x|y)
def gxor(a,b):return c.gate((a,b),lambda x,y:x^y)
def neg(a):return c.gate((a,),lambda x:1-x)
def mux(s,a,b):return c.gate((s,a,b),lambda s,a,b:a if s else b)
B=[[zero]*m for _ in range(m)];good=one
for i in range(slots):
    active=i*(m+1)
    v=[band(active,active+1+j) for j in range(m)]
    ins=zero
    for j in reversed(range(m)):
        old=B[j]
        use=band(v[j],old[j]);insert=band(v[j],neg(old[j]))
        ins=bor(ins,insert)
        B[j]=[mux(insert,a,b) for a,b in zip(v,old)]
        v=[band(gxor(a,band(use,b)),neg(insert)) for a,b in zip(v,old)]
    good=band(good,bor(neg(active),ins))
c.C.append(((good,1),));raw=c.raw()
H=spaces(2,2)
def asint(v):return sum(a<<i for i,a in enumerate(v))
def span(vs):
    S={0}
    for v in vs:S|={x^v for x in S}
    return S
def basis(S):
    B=[];T={0}
    for v in sorted(S):
        if v not in T:B.append(v);T|={a^v for a in T}
    assert T==S
    return B
def primary(A,B):
    x=[]
    for vs in (A,B):
        for i in range(2):
            if i<len(vs):x.extend((1,*bits(m,vs[i])))
            else:x.extend((0,*bits(m,0)))
    return tuple(x)
E,parsed=yes();qpack=0;rawchecks=0
for A,B in product(H,repeat=2):
    X=basis(set(map(asint,A)));Y=basis(set(map(asint,B)))
    a=c.assignment(primary(X,Y));ok=len(A&B)==1
    assert bool(a[good])==ok and N.raw_verify(raw,a)==ok
    assert (rank(X+Y)==len(X)+len(Y))==ok
    rawchecks+=1
    if ok and not qpack:packet(E,parsed,raw,a);qpack+=1
# Proper U=span(e0,e1,e2), V=span(e0,e1,e3), overlap actual H.
rng=random.Random(2241)
for _ in range(40):
    A=[rng.randrange(8) for _ in range(rng.randrange(3))]
    B=[(x&3)|((x>>2)<<3) for x in [rng.randrange(8) for _ in range(rng.randrange(3))]]
    U=span(A);V=span(B);HH={0,1,2,3}
    expected=rank(A)==len(A) and rank(B)==len(B) and len((U&HH)&(V&HH))==1
    assert (rank(A+B)==len(A+B))==expected
    a=c.assignment(primary(A,B));assert bool(a[good])==expected and N.raw_verify(raw,a)==expected
    rawchecks+=1
print('actual fixed rank-flag CNF cross checks',rawchecks,'full old Q',qpack,'gates',len(c.g),'raw bits',len(raw))
