"""Deterministic F2 decision and actual factor reconstruction for concise
square binary tensors at the minimal possible rank n, no extension witness.
Bit rows are internal linear-algebra representations; every original dense
tensor bit is physically accessible. No exhaustive eigenspace enumeration.
"""
from itertools import product
from pathlib import Path
from functools import reduce
from random import Random
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3153_C3160/ROOT3159'))
import powers as PW
xor=lambda xs:reduce(int.__xor__,xs,0)
def rowbits(a):return sum(v<<i for i,v in enumerate(a))
def bits(a,n):return tuple((a>>i)&1 for i in range(n))
def mat(A,n):return tuple(rowbits(A[i*n:(i+1)*n])for i in range(n))
def eye(n):return tuple(1<<i for i in range(n))
def tr(A,n):return tuple(rowbits((a>>j)&1 for a in A)for j in range(n))
def mv(A,x):return rowbits((a&x).bit_count()&1 for a in A)
def mm(A,B):return tuple(xor(B[j]for j in range(len(B))if a>>j&1)for a in A)
def add(A,B):return tuple(a^b for a,b in zip(A,B))
def rref(A,n):
    rows=[a for a in A if a];piv=[];r=0
    for j in range(n):
        k=next((k for k in range(r,len(rows))if rows[k]>>j&1),None)
        if k is None:continue
        rows[r],rows[k]=rows[k],rows[r]
        for k in range(len(rows)):
            if k!=r and rows[k]>>j&1:rows[k]^=rows[r]
        piv.append(j);r+=1
    return rows[:r],piv
def rank(A,n):return len(rref(A,n)[1])
def ker(A,n):
    R,piv=rref(A,n);p=set(piv);out=[]
    for j in range(n):
        if j not in p:out.append((1<<j)^xor(1<<i for a,i in zip(R,piv)if a>>j&1))
    assert all(mv(A,v)==0 for v in out)
    return out
def inv(A):
    n=len(A);R,piv=rref([a|(1<<(n+i))for i,a in enumerate(A)],n)
    if len(piv)!=n:return None
    assert [a&((1<<n)-1)for a in R]==list(eye(n))
    return tuple(a>>n for a in R)
def slices(T,n):return tuple(tuple(rowbits(T[(i*n+j)*n+h]for j in range(n))for i in range(n))for h in range(n))
def concise(T,n):
    for axis in range(3):
        rows=[]
        for a in range(n):
            row=[]
            for b,c in product(range(n),repeat=2):
                ijk=(a,b,c) if axis==0 else (b,a,c) if axis==1 else (b,c,a)
                i,j,h=ijk;row.append(T[(i*n+j)*n+h])
            rows.append(rowbits(row))
        if rank(rows,n*n)!=n:return False
    return True
def pair_basis(M,n):
    """Solve X M_h = M_h Y in 2n² literal coefficient bits."""
    eq=[]
    for B in M:
        C=tr(B,n)
        for i,j in product(range(n),repeat=2):
            # (XM)_ij = Σ_l X_i,l M_l,j; (MY)_ij = Σ_l M_i,l Y_l,j.
            eq.append((C[j]<<(i*n)) ^ xor(1<<(n*n+l*n+j)for l in range(n)if B[i]>>l&1))
    out=[]
    for q in ker(eq,2*n*n):
        mask=(1<<n)-1
        X=tuple((q>>(i*n))&mask for i in range(n))
        Y=tuple((q>>(n*n+i*n))&mask for i in range(n))
        assert all(mm(X,B)==mm(B,Y)for B in M)
        out.append((X,Y))
    return out
def splitting(L,n):
    """Refine by each operator's eigenvalue, using nullspace of restricted
    (A−eI) map. Each stage total subspace dimension at most n, no 2^n loop."""
    groups={():list(eye(n))}
    for A in L:
        nxt={}
        for label,vs in groups.items():
            V=tr(vs,n) # n×dim matrix of basis columns
            for e in (0,1):
                columns=[mv(A,v)^(v if e else 0)for v in vs]
                coeff=ker(tr(columns,n),len(vs))
                if coeff:nxt[label+(e,)]=[mv(V,q)for q in coeff]
        if sum(map(len,nxt.values()))!=n:return None
        groups=nxt
    return groups
def decision(T,n):
    """Return literal rank-n W2 word or None (for valid fully concise input);
    reject malformed/not-fully-concise guards separately."""
    if n<1 or len(T)!=n**3 or any(v not in (0,1)for v in T)or not concise(T,n):return 'guard',None
    M=slices(T,n);E=pair_basis(M,n)
    if len(E)!=n:return 'no',None
    X=[a for a,b in E];Y=[b for a,b in E]
    if any(mm(a,a)!=a for a in X+Y):return 'no',None
    if any(mm(a,b)!=mm(b,a)for L in (X,Y)for a in L for b in L):return 'no',None
    gx,gy=splitting(X,n),splitting(Y,n)
    if gx is None or gy is None or gx.keys()!=gy.keys()or len(gx)!=n:return 'no',None
    lab=sorted(gx)
    if any(len(gx[k])!=1 or len(gy[k])!=1 for k in lab):return 'no',None
    U=tr([gx[k][0]for k in lab],n);Q=tr([gy[k][0]for k in lab],n)
    Ui,Qi=inv(U),inv(Q)
    if Ui is None or Qi is None:return 'no',None
    C=[mm(mm(Ui,B),Q)for B in M]
    if any(a&~(1<<i)for B in C for i,a in enumerate(B)):return 'no',None
    Ucols=tr(U,n)
    w=tuple(bits(Ucols[l],n)+bits(Qi[l],n)+tuple((B[l]>>l)&1 for B in C)for l in range(n))
    if not PW.cp(T,n,w,int.__and__):return 'no',None
    return 'yes',w
def conj_tensor(T,n,L,R,W):
    """Three independent invertible binary mode maps."""
    M=slices(T,n)
    M=[mm(mm(L,B),tr(R,n))for B in M]
    out=[tuple(xor(M[h][i]for h in range(n)if W[j]>>h&1)for i in range(n))for j in range(n)]
    return tuple(out[h][i]>>j&1 for i,j,h in product(range(n),repeat=3))
def random_inv(n,rng):
    A=list(eye(n))
    if n>1:
        for _ in range(5*n):
            i,j=rng.sample(range(n),2);A[i]^=A[j]
    assert inv(A) is not None
    return tuple(A)
def main():
    # exact exhaustive 2³ comparison against all binary rank<=2 tensors.
    words={tuple(a[i]&b[j]&c[h]for i,j,h in product(range(2),repeat=3))for a,b,c in product(tuple(product((0,1),repeat=2)),repeat=3)}
    w2={tuple(a^b for a,b in zip(x,y))for x,y in product(words,repeat=2)}
    ct={'guard':0,'yes':0,'no':0};allwords=0
    for T in product((0,1),repeat=8):
        status,w=decision(T,2);ct[status]+=1
        if status!='guard':
            assert (status=='yes')==(T in w2)
            if w is not None:assert PW.cp(T,2,w,int.__and__);allwords+=1
    print('exhaustive binary 2³',ct,'actual reconstructed words',allwords,'rank2 set',len(w2))
    rng=Random(3167);nchecks=0
    for n in range(1,8):
        for a in range(12):
            # positive D_n and negative D_(n−2)⊕S (or only S for n=2)
            pos=PW.diag(n)
            neg=(PW.M if n==2 else PW.block(PW.diag(n-2),PW.M))if n>=2 else None
            maps=[random_inv(n,rng)for _ in range(3)]
            for T,s in [(pos,'yes')]+([]if neg is None else[(neg,'no')]):
                T=conj_tensor(T,n,*maps)
                status,w=decision(T,n);assert status==s
                if w is not None:assert PW.cp(T,n,w,int.__and__)
                nchecks+=1
    print('literal mode-transformed positives and split negatives',nchecks)
    guards=0;yes=0;no=0
    for _ in range(80):
        T=tuple(rng.randrange(2)for _ in range(27))
        status,w=decision(T,3)
        if status=='yes':assert PW.cp(T,3,w,int.__and__);yes+=1
        elif status=='guard':guards+=1
        else:no+=1
    print('arbitrary binary 3³ sanity (not rank oracle)',yes,no,guards)
if __name__=='__main__':main()
