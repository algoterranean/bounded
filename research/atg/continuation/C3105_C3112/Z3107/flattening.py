"""Exact actual raw ROOT3063 normalized flattening certificates, F2.
Uses Z3099 Berkowitz and original gate/field parser; old controls print separately."""
from pathlib import Path
import itertools as it,sys,random
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3097_C3104/Z3099'))
import diagonal as Z
R=Z.R;P=R.P; DAG=Z.DAG;detval=Z.detval
rng=random.Random(3107)
def minor(M,k):
    # Complete pivoting: track original rows, columns; leading pivot minors
    # of original reordered matrix nonzero by Schur-complement invariant.
    if not M or not M[0] or k>=min(len(M),len(M[0])):return None
    A=[list(row) for row in M];r=len(A);c=len(A[0]);I=list(range(r));J=list(range(c))
    for t in range(k+1):
        ij=next(((i,j) for i in range(t,r) for j in range(t,c) if A[i][j]),None)
        if ij is None:return None
        i,j=ij
        A[i],A[t]=A[t],A[i];I[i],I[t]=I[t],I[i]
        J[j],J[t]=J[t],J[j]
        for row in A:row[j],row[t]=row[t],row[j]
        for i in range(t+1,r):
            if A[i][t]:A[i]=[x^y for x,y in zip(A[i],A[t])]
    return I[:k+1],J[:k+1]
def flat(T,d,ax):
    oth=[i for i in range(3) if i!=ax]
    ij=list(it.product(*(range(d[i]) for i in oth)))
    ind=[]
    for r in range(d[ax]):
        row=[]
        for h in ij:
            c=[None]*3;c[ax]=r
            for j,v in zip(oth,h):c[j]=v
            row.append((c[0]*d[1]+c[1])*d[2]+c[2])
        ind.append(row)
    return [[T[j] for j in row] for row in ind],ind
def selected(T,d,k,axes=(0,1,2)):
    for ax in axes:
        M,ind=flat(T,d,ax);p=minor(M,k)
        if p is not None:
            I,J=p;return ax,I,J,[[ind[i][j] for j in J] for i in I]
    return None
def cert(T,d,k,axes=(0,1,2)):
    p=selected(T,d,k,axes)
    if p is None:return None
    n,mon=R.dims_eq(d,k);C=DAG(n+len(mon)+n);X=C.X
    _,I,J,idx=p
    assert detval([[T[h] for h in r] for r in idx],0b11)==1
    M=[[C.sum(C.mul(C.mul(X[a],X[b]),X[c]) for a,b,c in mon[h]) for h in row] for row in idx]
    MY=[[C.add(v,X[n+h]) for v,h in zip(r,s)] for r,s in zip(M,idx)]
    z=C.add(C.det(MY),C.det(M));assert z==len(C.G)-1
    G=C.G;dd=R.syn_degree(G);assert dd<=3*(k+1)
    D=max(1,3*dd);m=max(4,(D+1).bit_length()+3)
    f=next((1<<m)|j for j in range(1,1<<m,2) if P.irr((1<<m)|j,m));assert P.irr(f,m) and (1<<m)>8*D
    q=P.code(G);assert P.parser(q,n+len(mon)+n)==G
    packet=P.enc([q,P.bits(f,m+1)]);assert P.dec(packet)==[q,P.bits(f,m+1)]
    return n,mon,G,packet,m,f,p
# Independent exhaustive minor test for all binary matrices through 3x3.
checks=0
for r,c in [(1,1),(2,2),(2,3),(3,2),(3,3)]:
    for v in it.product((0,1),repeat=r*c):
        M=[list(v[i*c:(i+1)*c]) for i in range(r)]
        for k in range(min(r,c)):
            valid=any(detval([[M[i][j] for j in J] for i in I],0b11) for I in it.combinations(range(r),k+1) for J in it.combinations(range(c),k+1))
            p=minor(M,k);assert (p is not None)==valid
            if p is not None:
                I,J=p;assert detval([[M[i][j] for j in J] for i in I],0b11)==1
            checks+=1
# Non-diagonal and non-square random tensors: force every axis, when possible.
cases=tests=rejects=0;axis_count=[0,0,0];maxbits=0
for d,k in [((2,3,4),1),((3,2,3),1),((3,4,2),1),((3,3,3),2),((4,2,4),2)]:
    N=d[0]*d[1]*d[2]
    for _ in range(3):
        T=tuple(rng.randrange(2) for _ in range(N))
        for ax in range(3):
            q=cert(T,d,k,(ax,))
            if q is None:continue
            n,mon,G,packet,m,f,p=q
            for _ in range(6):
                x=[rng.getrandbits(m) for i in range(n)]
                assert P.evalg(G,x+[0]*(N+n),f)==0
                assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
                bad=G+[(1,0,0),(3,len(G)-1,len(G))]
                assert P.evalg(bad,x+[0]*(N+n),f)==1
                tests+=1;rejects+=1
            maxbits=max(maxbits,len(packet));cases+=1;axis_count[ax]+=1
# Known W tensor rank3 over F2, all flattenings rank≤2. Exhaustive sum of
# <=2 rank-one terms, independent explicit <=3 unit tensor expression.
d=(2,2,2);W=tuple(int(i+j+h==1) for i,j,h in it.product(range(2),repeat=3))
V=list(it.product((0,1),repeat=2))
T1={tuple(a[i]&b[j]&c[h] for i,j,h in it.product(range(2),repeat=3)) for a,b,c in it.product(V,repeat=3)}
assert selected(W,d,2) is None
assert W not in {tuple(x^y for x,y in zip(a,b)) for a,b in it.product(T1,repeat=2)}
assert W==tuple(int(i==1 and j==0 and h==0)^int(i==0 and j==1 and h==0)^int(i==0 and j==0 and h==1) for i,j,h in it.product(range(2),repeat=3))
# Entire flattening obstruction absent for generated rank<=k tensors.
safe=0
for _ in range(100):
    d=(3,2,3);k=2;n,mon=R.dims_eq(d,k);x=[rng.randrange(2) for _ in range(n)]
    T=tuple(R.sumxor(x[a]&x[b]&x[c] for a,b,c in ts) for ts in mon)
    assert selected(T,d,k) is None;safe+=1
print('new exhaustive original-minor tests',checks,'actual normalized IPS cases',cases,'axes',axis_count,'extension identity pairs',tests,'mutations rejected',rejects,'max paid bits',maxbits,'safe planted',safe,'W rank1 vector possibilities',len(T1),'W rank2 pair checks',len(T1)**2)
