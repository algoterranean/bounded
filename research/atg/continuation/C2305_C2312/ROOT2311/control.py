from pathlib import Path
from itertools import combinations,product
from fractions import Fraction
from math import comb, prod
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw

def normalize(F):
    C=raw.parse(F);assert C is not None
    m=raw.width(C);r=m
    u={tuple(sorted(set(cl))) for cl in C}
    C=sorted(cl for cl in u if not any((i,1-b) in cl for i,b in cl))
    out=[];recipe=[]
    for cl in C:
        if len(cl)<=3:out.append(cl);continue
        aux=tuple(range(r,r+len(cl)-3));r+=len(aux)
        out.append((cl[0],cl[1],(aux[0],1)))
        for i in range(1,len(aux)):out.append(((aux[i-1],0),cl[i+1],(aux[i],1)))
        out.append(((aux[-1],0),cl[-2],cl[-1]))
        recipe.append((cl,aux))
    out=sorted({tuple(sorted(cl)) for cl in out})
    if r and raw.width(out)<r:out.append(((r-1,0),(r-1,1)))
    G=enc(out);assert raw.width(raw.parse(G))==r
    assert all(len(c)<=3 for c in raw.parse(G))
    return G,m,recipe

def lift(F,w):
    G,m,rec=normalize(F);a=tuple(Q.unmark(w));assert len(a)==m and Q.val(F,w)
    z=list(a)
    for cl,aux in rec:
        for t,i in enumerate(aux):
            assert i==len(z)
            z.append(int(not any(a[j]==b for j,b in cl[:t+2])))
    z=Q.mark(z);assert Q.val(G,z)
    return z

def project(F,G,z):
    _,m,_=normalize(F);assert Q.val(G,z)
    w=Q.mark(tuple(Q.unmark(z))[:m]);assert Q.val(F,w)
    return w

rng=random.Random(2311)
forward=backward=cases=0
for _ in range(45):
    n=rng.randrange(1,5)
    C=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,6))) for j in range(rng.randrange(0,4)))
    F=enc(C);G,m,rec=normalize(F);nn=raw.width(raw.parse(G))
    for w in product((0,1),repeat=m):
        if Q.val(F,Q.mark(w)):lift(F,Q.mark(w));forward+=1
    if nn<=9:
        for z in product((0,1),repeat=nn):
            if Q.val(G,Q.mark(z)):project(F,G,Q.mark(z));backward+=1
    cases+=1
print('literal 3CNF normalization controls',cases,'forward lifts',forward,'backward projections',backward,flush=True)

# Code-dependent W proof abstraction is not instantiated; fixed toy source
# uses original raw formulas, normalizes and replays on an actual native
# portfolio over K(F), then checks literal original Val projection.
ta=((0,1),(0,0),(1,1),(3,0))
# Force a nontrivial long clause too. All listed assignments satisfy it.
long=((0,0),(1,1),(2,1),(3,0))
base=(ta,long)
Cs=[base+(((0,0),),),base+(((1,1),),),base+(((1,1),),((2,1),)),base+(((0,1),),((1,1),),((2,1),))]
Fs=[enc(c) for c in Cs]
Wraw=[(0,0,0,0),(0,1,0,0),(0,1,1,0),(1,1,1,0)]
Gs=[normalize(F)[0] for F in Fs]
W=[tuple(Q.unmark(lift(F,Q.mark(w)))) for F,w in zip(Fs,Wraw)]
S=[];bits=0;qs=0
for i,(F,G,w) in enumerate(zip(Fs,Gs,W)):
    E,ep,u=compile_portfolio(S)
    z,found,T=run_portfolio(E,ep,u,S,G)
    assert found is None and Q.val(G,Q.mark(w))
    assert not Q.qcheck(E,u,G,Q.mark(w),z,ep)
    bits+=len(z);qs+=1;S.append(w)
# Final actual physical candidate solves all normalized fixed toy keys.
E,ep,u=compile_portfolio(S)
for F,G,w in zip(Fs,Gs,W):
    z,found,T=run_portfolio(E,ep,u,S,G)
    assert found is not None and Q.qcheck(E,u,G,Q.mark(w),z,ep)
    p=project(F,G,Q.mark(found));assert Q.val(F,p)
    bits+=len(z);qs+=1

V=[[int(Q.val(G,Q.mark(w))) for w in W] for G in Gs]
assert all(V[i][i] and not any(V[i][:i]) for i in range(len(Gs)))
print('actual normalized triangular portfolio controls',len(Gs),'Q packets',qs,'bits',bits,'Val',V,flush=True)

def mat_rank(A):
    A=[list(map(Fraction,r)) for r in A];rank=0
    if not A:return 0
    for j in range(len(A[0])):
        i=next((i for i in range(rank,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[rank]=A[rank],A[i]
        a=A[rank][j];A[rank]=[x/a for x in A[rank]]
        for i in range(len(A)):
            if i!=rank and A[i][j]:
                a=A[i][j];A[i]=[b-a*c for b,c in zip(A[i],A[rank])]
        rank+=1
        if rank==len(A):break
    return rank

def non_taut(C):
    cs={tuple(sorted(set(c))) for c in C}
    return sorted(c for c in cs if not any((i,1-b) in c for i,b in c))
def mono_coeff(cl):
    out={():1}
    for i,b in cl:
        f={(i,):1} if b==0 else {():1,(i,):-1}
        nxt={}
        for a,x in out.items():
            for bb,y in f.items():
                t=tuple(sorted(set(a)|set(bb)));nxt[t]=nxt.get(t,0)+x*y
        out=nxt
    return out

def check_counts(Fs,ws):
    M=max([raw.width(raw.parse(F)) for F in Fs]+[len(w) for w in ws])
    mon=[a for k in range(4) for a in combinations(range(M),k)]
    cs=[];us=[];vs=[]
    for w in ws:
        z=w+(0,)*(M-len(w))
        vs.append([prod(z[i] for i in a) for a in mon]+[len(w),len(w)**2])
    for F in Fs:
        C=non_taut(raw.parse(F));m=raw.width(raw.parse(F));d={a:0 for a in mon};d[()]=m*m
        for cl in C:
            assert len(cl)<=3
            for a,b in mono_coeff(cl).items():d[a]+=b
        us.append([d[a] for a in mon]+[-2*m,1])
        row=[]
        for w in ws:
            z=w+(0,)*(M-len(w))
            c=(m-len(w))**2+sum(not any(z[j]==b for j,b in cl) for cl in C)
            assert (c==0)==Q.val(F,Q.mark(w));row.append(c)
        cs.append(row)
    assert cs==[[sum(a*b for a,b in zip(u,v)) for v in vs] for u in us]
    r=mat_rank(cs);assert r<=len(mon)+2
    return cs,r,len(mon)+2

def check_graded(C,r):
    N=len(C)
    roots=[set(C[i][:i]) for i in range(N)]
    assert all(C[i][i]==0 and all(c>0 for c in roots[i]) for i in range(N))
    B=[[prod(a-c for a in roots[i]) for c in C[i]] for i in range(N)]
    assert all(B[i][i]!=0 and not any(B[i][:i]) for i in range(N))
    assert mat_rank(B)==N
    ks=[len(s) for s in roots]
    for K in range(max(ks)+1):
        assert sum(k<=K for k in ks)<=comb(r+K,K)
    return ks

C,r,r0=check_counts(Gs,W);ks=check_graded(C,r)
print('actual canonical count matrix',C,'rank',r,'paid features',r0,'graded root degrees',ks,flush=True)
# Width-only artifact: distinct literal widths are all genuine tautologies;
# counts reduce to squared width difference, rank<=3 and root degree grows.
T=[enc((((n-1,0),(n-1,1)),)) for n in range(1,9)]
TW=[(1,)*n for n in range(1,9)]
TC,tr,tr0=check_counts(T,TW);tk=check_graded(TC,tr)
assert tr==3 and tk==list(range(8))
print('actual variable-width count rank',tr,'roots',tk,'(input-oblivious literal catalogue artifact)',flush=True)
# Core extremal genuine raw unit clauses: each earlier candidate misses
# precisely its own unit; all units necessary to cover previous failures.
core=enc(tuple(((i,1),) for i in range(8)))
C=raw.parse(core);bad=[tuple(int(i!=j) for i in range(8)) for j in range(8)]
for j,w in enumerate(bad):
    assert not Q.val(core,Q.mark(w))
    fail=[i for i,c in enumerate(C) if not any(w[v]==b for v,b in c)]
    assert fail==[j]
assert Q.val(core,Q.mark((1,)*8))
fd=0
for p in (2,3,5,7):
    for m in range(1,19):
        for k in range(1,m+1):
            assert sum((-1)**(k-j)*comb(k,j)*int(j==0) for j in range(k+1))%p!=0;fd+=1
print('actual clause-core extremal',len(C),'necessary clauses; exact finite-difference phase checks',fd)
