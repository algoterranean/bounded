from itertools import product
from random import Random
from pathlib import Path
import importlib.util,sys
rng=Random(1547)

def xor(a,b):return tuple(x^y for x,y in zip(a,b))
def matv(A,x):return tuple(sum(a*b for a,b in zip(row,x))%2 for row in A)
def mm(A,B):return [[sum(x*y for x,y in zip(row,col))%2 for col in zip(*B)] for row in A]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def madd(A,B):return [[x^y for x,y in zip(a,b)] for a,b in zip(A,B)]
def rank(A):
    A=[list(x) for x in A]
    if not A:return 0
    r=0
    for j in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][j]),None)
        if i is None:continue
        A[r],A[i]=A[i],A[r]
        for k in range(r+1,len(A)):
            if A[k][j]:A[k]=list(xor(A[k],A[r]))
        r+=1
        if r==len(A):break
    return r
def inv(A):
    n=len(A);Z=[list(row)+eye(n)[i] for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if Z[j][i])
        Z[i],Z[j]=Z[j],Z[i]
        for k in range(n):
            if k!=i and Z[k][i]:Z[k]=list(xor(Z[k],Z[i]))
    return [row[n:] for row in Z]
def randomInv(n):
    A=eye(n)
    for _ in range(n*4):
        if n>1:
            i,j=rng.sample(range(n),2);A[i]=list(xor(A[i],A[j]))
    return A
def evalpoly(terms,x):return sum(int(all(x[i] for i in t)) for t in terms)%2

weighted=paritychecks=0
for n in range(1,7):
    for trial in range(70):
        mu=[rng.randrange(1,5) for _ in range(n)]
        roworder=list(range(n));rng.shuffle(roworder)
        lam=[mu[j] for j in roworder]
        M=[[0]*n for _ in range(n)]
        for w in sorted(set(mu)):
            R=[i for i in range(n) if lam[i]==w];C=[j for j in range(n) if mu[j]==w]
            block=randomInv(len(C))
            for i,ii in enumerate(R):
                for j,jj in enumerate(C):M[ii][jj]=block[i][j]
            for ii in R:
                for j in range(n):
                    if mu[j]<w:M[ii][j]=rng.randrange(2)
        assert rank(M)==n
        E=[]
        for i in range(n):
            terms=[(j,) for j in range(n) if M[i][j]]
            if rng.randrange(2):terms.append(())
            for x,y in product(range(n),repeat=2):
                if x<y and mu[x]+mu[y]<=lam[i] and rng.randrange(3)==0:terms.append((x,y))
            assert all(sum(mu[j] for j in t)<=lam[i] for t in terms)
            E.append(terms)
        def T(x):return tuple(1^x[i]^evalpoly(E[i],x) for i in range(n))
        sols=[x for x in product((0,1),repeat=n) if T(x)==x]
        # constructive weighted block solve; eliminate lower observations
        ans=[0]*n
        for w in sorted(set(mu)):
            R=[i for i in range(n) if lam[i]==w];C=[j for j in range(n) if mu[j]==w]
            rhs=[1^evalpoly(E[i],ans) for i in R]
            sol=matv(inv([[M[i][j] for j in C] for i in R]),rhs)
            for j,x in zip(C,sol):ans[j]=x
        assert sols==[tuple(ans)]
        weighted+=1;paritychecks+=1

residual=zeroD=0
for n in range(2,7):
    for _ in range(65):
        k=rng.randrange(1,n+1);ell=rng.randrange(1,n+1)
        K=randomInv(n);A=madd(inv(K),eye(n));c=tuple(rng.randrange(2) for _ in range(n))
        B=[[rng.randrange(2) for j in range(ell)] for i in range(n)]
        C=[[rng.randrange(2) for j in range(n)] for i in range(k)]
        D=mm(mm(C,K),B);y0=matv(mm(C,K),c)
        tab={y:tuple(rng.randrange(2) for _ in range(ell)) for y in product((0,1),repeat=k)}
        phi=lambda y:tab[y]
        def T(m):return xor(xor(matv(A,m),c),matv(B,phi(matv(C,m))))
        # Extract spanning independent image columns
        basis=[]
        for d in zip(*D):
            if rank(list(zip(*(basis+[d]))))>len(basis):basis.append(tuple(d))
        def P(z):return tuple(sum(z[j]*basis[j][i] for j in range(len(basis)))%2 for i in range(k))
        ztable={P(z):z for z in product((0,1),repeat=len(basis))}
        reduced=[]
        for z in ztable.values():
            y=xor(y0,P(z))
            if z==ztable[matv(D,phi(y))]:
                mmask=matv(K,xor(c,matv(B,phi(y))))
                assert matv(C,mmask)==y and T(mmask)==mmask
                reduced.append(mmask)
        full=[m for m in product((0,1),repeat=n) if T(m)==m]
        assert sorted(reduced)==sorted(full)
        if not basis:assert len(full)==1;zeroD+=1
        residual+=1

# Genuine original marked raw class header and physical first-terminal
# control, using unchanged repository native wrapper/row semantics.
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
def tag(b):return ((0,0),(0,1)) if b else ((0,1),(0,0))
def make(j,m,T):
    k=max(1,(len(m)-1).bit_length())
    bits=tuple((j>>i)&1 for i in reversed(range(k)))
    prefix=tuple(tag(b) for b in (1,0,0,1,*bits))
    F=list(prefix)
    F.append(((0,1),) if T(m)[j] else ())
    F += [((0,1),(0,0))]*(sum(m)+j+1)
    return N.encode_formula(F),N.encode_formula(prefix)
def T1(m):return (1^m[0]^m[1],1^m[1]^m[0],1^(m[0]&m[1]))
def T2(m):
    y=(m[0]^m[1],m[2]^m[3]);p=((1^y[0])&y[1],y[0]^y[1])
    return (p[0],p[0],1^p[1],p[1])
fixtures=[(T1,(1,1,0)),(T2,(1,1,0,1))]
runs=0;rowcount=0
for T,m in fixtures:
    assert T(m)==m
    trie=[{}];end={}
    for j in range(len(m)):
        raw,prefix=make(j,m,T)
        s=0
        for b in prefix:
            if b not in trie[s]:trie[s][b]=len(trie);trie.append({})
            s=trie[s][b]
        end[s]=m[j]
    q=len(trie)
    def row(s,a,w):
        if s in end:return N.Row(q if end[s] else q+1,(0,)*5+(1,)+(1,)*5)
        if a==0:return N.Row(0,(0,)*5+(2,)+(1,)*5)
        if a==3 or a-1 not in trie[s]:return N.Row(q+1,(0,)*5+(1,)+(1,)*5)
        return N.Row(trie[s][a-1],(0,)*5+(2,)+(1,)*5)
    rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
    assert len(rows)==q*972 and all(t.dest<=q+1 and len(t.actions)==11 and max(t.actions)<3 for t in rows)
    rowcount+=len(rows)
    def actual(s,a,w):return rows[N.scan_index(s,a,w)]
    for j in range(len(m)):
        raw,prefix=make(j,m,T)
        machine=N.Machine(raw,5,q,actual);machine.run(len(raw)+2)
        assert machine.s==(q if m[j] else q+1) and 0<machine.t<=len(raw)+2
        if m[j]:assert N.raw_verify(raw,(1,))
        else:assert not N.raw_verify(raw,(0,)) and not N.raw_verify(raw,(1,))
        runs+=1
print(f"PASS {weighted} actual source weighted linear solves/parity counts; {residual} reduced-residual equivalence controls ({zeroD} zero syndrome); {rowcount} legal native rows; {runs} genuine physical first terminals")
