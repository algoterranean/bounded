from itertools import product,combinations
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1586)
def W(n):return list(product((0,1),repeat=n))
def rank(rows,p):
    A=[list(r) for r in rows]
    if not A:return 0
    r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];a=pow(A[r][j]%p,-1,p)
        A[r]=[a*x%p for x in A[r]]
        for k in range(r+1,len(A)):
            a=A[k][j]%p;A[k]=[(u-a*v)%p for u,v in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r
def nu(x,D):
    return tuple(int(all(x[j] for j in J)) for d in range(min(len(x),D)+1) for J in combinations(range(len(x)),d))
def menu(S,D,p):
    M=[];basis={}
    def reduce(v):
        v=list(v)
        for j in sorted(basis):
            a=v[j]%p
            if a:v=[(x-a*y)%p for x,y in zip(v,basis[j])]
        return v
    for x in S:
        v=reduce(nu(x,D))
        if any(v):
            j=next(i for i,t in enumerate(v) if t)
            a=pow(v[j],-1,p);basis[j]=[a*t%p for t in v];M.append(x)
    assert all(not any(reduce(nu(x,D))) for x in S)
    return M
def affine_pred(x,A,b,p):return all(sum(a*v for a,v in zip(row,x))%p==c for row,c in zip(A,b))
checks=menus=0
for p in (2,3,5):
    for _ in range(45):
        n=5;D=rng.randrange(1,3)
        S=[x for x in W(n) if rng.randrange(3)==0];M=menu(S,D,p);menus+=1
        for __ in range(8):
            cs=[rng.randrange(p) for _ in nu((0,)*n,D)]
            f=lambda x:sum(a*b for a,b in zip(cs,nu(x,D)))%p
            assert any(f(x) for x in S)==any(f(x) for x in M);checks+=1
# Actual raw affine query: use actual old CNF and truth-table compiler only for tiny tests.
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
rawchecks=lifts=0
for _ in range(80):
    n=4;r=2;s=2
    R=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(4))]
    R.append(((n-1,0),(n-1,1)))
    rawR=Nw.encode_formula(R);S=[x for x in W(n) if Nw.raw_verify(rawR,x)];M=menu(S,r,2)
    for __ in range(5):
        A=[rng.choice(W(n)) for _ in range(r)];B=[rng.choice(W(s)) for _ in range(r)];d=rng.choice(W(r))
        # Depend on the actual menu to select orientation/target, illustrating closure over code-visible data.
        if M:A[0]=M[-1];d=(sum(M[0])%2,d[1])
        def accept(w):return Nw.raw_verify(rawR,w[:n]) and all((sum(a*x for a,x in zip(ar,w[:n]))+sum(b*z for b,z in zip(br,w[n:])))%2==c for ar,br,c in zip(A,B,d))
        F=[tuple((j,1-b) for j,b in enumerate(w)) for w in W(n+s) if not accept(w)]
        F.append(((n+s-1,0),(n+s-1,1)));raw=Nw.encode_formula(F)
        allw=[w for w in W(n+s) if accept(w)]
        known=[x+z for x in M for z in W(s) if accept(x+z)]
        assert bool(allw)==bool(known);rawchecks+=1
        if known:assert Nw.raw_verify(raw,known[0]);lifts+=1
# Exact finite differences yield Boolean multilinear coefficients; digit indicators have bounded degree.
modchecks=modmenu=0
for p,h,n in [(2,1,6),(2,2,6),(2,3,7),(3,1,6),(3,2,7),(5,1,6)]:
    Q=p**h;D=Q-1
    for _ in range(15):
        a=[rng.randrange(Q) for _ in range(n)];d=rng.randrange(Q)
        f=lambda x:int(sum(ai*xi for ai,xi in zip(a,x))%Q==d)
        for J in combinations(range(n),min(D+1,n)):
            if len(J)<=D:continue
            coeff=sum((-1)**(len(J)-len(T))*f(tuple(int(i in T) for i in range(n))) for jj in range(len(J)+1) for T in combinations(J,jj))%p
            assert coeff==0;modchecks+=1
        S=[x for x in W(n) if rng.randrange(3)==0];M=menu(S,D,p)
        assert any(f(x) for x in S)==any(f(x) for x in M);modmenu+=1
# Diagonal pivot p^a and zero rows: actual existential z condition and menu detection.
pivot=0
for p,h in [(2,3),(3,2)]:
    Q=p**h;n=5
    for a in range(h+1):
        # a==h models zero row.
        D=p**a-1;S=[x for x in W(n) if rng.randrange(2)];M=menu(S,D,p)
        for _ in range(8):
            coeff=[rng.randrange(Q) for _ in range(n)];b=rng.randrange(Q)
            f=lambda x:(b-sum(c*v for c,v in zip(coeff,x)))%p**a==0
            for x in S:
                assert f(x)==any((sum(c*v for c,v in zip(coeff,x))+p**a*z-b)%Q==0 for z in range(Q))
                pivot+=1
            assert any(f(x) for x in S)==any(f(x) for x in M)
print(f"menu spans {menus}; dynamic polynomial tests {checks}; actual raw affine queries {rawchecks}; lifts {lifts}; modular degree checks {modchecks}; modular menu tests {modmenu}; genuine pivot constraints {pivot}")
