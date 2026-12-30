"""Actual first Koszul flattening rank cert in ROOT3063 paid F2 encoding.
K rows: (i,j,h) with i<j in exterior coordinate, C index h.
K cols: (t,b) (A index t, B index b).
Over F2 K_{(i,j,h),(t,b)} = [t=j] T_{i,b,h} + [t=i] T_{j,b,h}.
Includes all three exterior axes and both choices of other axis orientation.
Historical module imports print older controls separately."""
from pathlib import Path
import itertools as it,random,sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3105_C3112/Z3107'))
import flattening as F
P=F.P;R=F.R;DAG=F.DAG
rng=random.Random(3115)
def mapK(d,ax=0,bax=1):
    cax=3-ax-bax;assert sorted((ax,bax,cax))==[0,1,2]
    a,b,c=d[ax],d[bax],d[cax]
    def idx(i,j,h):
        v=[None]*3;v[ax]=i;v[bax]=j;v[cax]=h
        return (v[0]*d[1]+v[1])*d[2]+v[2]
    rr=[(i,j,h) for i,j in it.combinations(range(a),2) for h in range(c)]
    cc=list(it.product(range(a),range(b)))
    return [[idx(i,z,h) if t==j else idx(j,z,h) if t==i else None
             for t,z in cc] for i,j,h in rr]
def mat(T,K):
    return [[0 if h is None else T[h] for h in row] for row in K]
def rank(M):
    if not M or not M[0]:return 0
    A=[list(row) for row in M];r=0
    for c in range(len(A[0])):
        j=next((i for i in range(r,len(A)) if A[i][c]),None)
        if j is None:continue
        A[j],A[r]=A[r],A[j]
        for i in range(r+1,len(A)):
            if A[i][c]:A[i]=[x^y for x,y in zip(A[i],A[r])]
        r+=1
    return r
def cert(T,d,k,ax,bax):
    K=mapK(d,ax,bax);r0=d[ax]-1;q=k*r0
    if r0==0 or not K or not K[0] or q>=min(len(K),len(K[0])):return None
    minor=F.minor(mat(T,K),q)
    if minor is None:return None
    I,J=minor;ind=[[K[i][j] for j in J] for i in I]
    n,mon=R.dims_eq(d,k);C=DAG(n+len(mon)+n);X=C.X
    # Share repeated CP coordinate polys and actual placeholders.
    H=[C.sum(C.mul(C.mul(X[a],X[b]),X[c]) for a,b,c in ts) for ts in mon]
    M=[[C.z if h is None else H[h] for h in row] for row in ind]
    MY=[[C.z if h is None else C.add(H[h],X[n+h]) for h in row] for row in ind]
    z=C.add(C.det(MY),C.det(M));assert z==len(C.G)-1
    G=C.G;dd=R.syn_degree(G);assert dd<=3*(q+1)
    D=max(1,3*dd);m=max(4,(D+1).bit_length()+3)
    f=next((1<<m)|j for j in range(1,1<<m,2) if P.irr((1<<m)|j,m))
    assert (1<<m)>8*D
    raw=P.code(G);assert P.parser(raw,n+len(mon)+n)==G
    pkt=P.enc([raw,P.bits(f,m+1)]);assert P.dec(pkt)==[raw,P.bits(f,m+1)]
    return n,mon,G,pkt,m,f,I,J
# Strict example; also compare row/column rank to independent elimination.
d=(3,3,3);T=tuple(int(len(set(z))==3) for z in it.product(range(3),repeat=3))
assert F.selected(T,d,3) is None
assert [rank(F.flat(T,d,i)[0]) for i in range(3)]==[3]*3
case=tests=rejects=0;maxbits=0
for ax,bax in it.permutations(range(3),2):
    K=mapK(d,ax,bax);assert rank(mat(T,K))==8
    assert F.minor(mat(T,K),7) is not None and F.minor(mat(T,K),8) is None
    q=cert(T,d,3,ax,bax);assert q is not None
    n,mon,G,pkt,m,f,I,J=q
    # Original selected minor—not row-reduced matrix coordinates.
    assert rank([[mat(T,K)[i][j] for j in J] for i in I])==7
    for _ in range(8):
        x=[rng.getrandbits(m) for i in range(n)]
        assert P.evalg(G,x+[0]*(len(T)+n),f)==0
        assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
        bad=G+[(1,0,0),(3,len(G)-1,len(G))]
        assert P.evalg(bad,x+[0]*(len(T)+n),f)==1
        tests+=1;rejects+=1
    maxbits=max(maxbits,len(pkt));case+=1
# Rank-one controls: exact formula and kernel over GF(2^m), zero vectors
# and t arbitrary. Compare matrix rank for all 2x2x2 and 3x2x2 vectors.
def rk1(a,b,c):
    return tuple(x&y&z for x,y,z in it.product(a,b,c))
r1=0
for d in [(2,2,2),(3,2,2),(3,3,3)]:
    Vs=[list(it.product((0,1),repeat=i)) for i in d]
    for a,b,c in it.product(*Vs):
        T=rk1(a,b,c)
        for ax,bax in it.permutations(range(3),2):
            A=mat(T,mapK(d,ax,bax))
            assert rank(A)<d[ax];r1+=1
# Random rank<=k planted controls.
safe=0
for _ in range(60):
    d=(3,3,3);k=rng.randrange(1,4);n,mon=R.dims_eq(d,k)
    x=[rng.randrange(2) for _ in range(n)]
    T=tuple(R.sumxor(x[a]&x[b]&x[c] for a,b,c in ts) for ts in mon)
    for ax,bax in it.permutations(range(3),2):
        assert cert(T,d,k,ax,bax) is None;safe+=1
print('new Koszul all-distinct axes',case,'mode ranks 3,3,3 Koszul rank 8 in every orientation, threshold 6','identity pairs',tests,'mutated rejects',rejects,'max paid bits',maxbits,'rank-one checks',r1,'planted safe',safe)
