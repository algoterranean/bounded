"""Finite controls for Z944: no proof of the old-language reversals."""
import random
rng=random.Random(944)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def zeros(n):return [[0]*n for _ in range(n)]
# mode=0: ordinary nonnegative integers; mode=-1: Boolean OR/AND; mode>0: field.
def add(a,b,mode):return int(bool(a or b)) if mode==-1 else (a+b)%mode if mode else a+b
def mul(a,b,mode):return int(bool(a and b)) if mode==-1 else (a*b)%mode if mode else a*b
def dot(xs,ys,mode):
    s=0
    for a,b in zip(xs,ys):s=add(s,mul(a,b,mode),mode)
    return s
def matmul(A,B,mode):
    return [[dot(row,col,mode) for col in zip(*B)] for row in A]
def tri(N,mode):
    n=len(N);B=eye(n)
    for i in range(n):
        for j in range(i):
            for v in range(n):B[i][v]=add(B[i][v],mul(N[i][j],B[j][v],mode),mode)
    return B
def aux2(N):
    n=len(N);d=n*(n+2);A=zeros(d);ix=lambda i:i*(n+2)+n+1
    for i in range(n):
        for j in range(n):
            r=i*(n+2)+j+1
            A[r][r-1]=1
            if j<i:A[r][ix(j)]=N[i][j]
        A[ix(i)][ix(i)-1]=1
    assert all(sum(x!=0 for x in row)<=2 for row in A)
    return A,ix
def get_block(B,t,u,n):
    return [row[u*n:(u+1)*n] for row in B[t*n:(t+1)*n]]
def shear(N,mode):
    n=len(N);B=eye(n);records=[]
    for i in range(n):
        S=[B[i][:]]
        for j in range(i):
            R=eye(n);R[i][j]=N[i][j]
            B=matmul(R,B,mode)
            S.append(B[i][:])
        records.append(S)
    return B,records
def shearvec_aggregate(N,mode):
    n=len(N);v=[1]+[0]*(n*n); histories=[]
    for j in range(n):v[1+j*n+j]=add(v[1+j*n+j],v[0],mode)
    for col in range(n):
        for i in range(n):
            for j in range(i):
                k=1+col*n+i;t=1+col*n+j
                v[k]=add(v[k],mul(N[i][j],v[t],mode),mode)
        histories.append(v[1+col*n:1+(col+1)*n])
    return [list(r) for r in zip(*histories)]
def addcert(a,b,W):
    c=0;s=0; carry=[0]
    for j in range(W):
        x=((a>>j)&1)+((b>>j)&1)+c
        s|=(x&1)<<j;c=x>>1;carry.append(c)
    assert c==0 and s==a+b
    for j in range(W):
        assert ((a>>j)&1)+((b>>j)&1)+carry[j]==((s>>j)&1)+2*carry[j+1]
    return s
def mulcert(a,b,W):
    s=0
    for j in range(W):
        t=(a<<j) if (b>>j)&1 else 0
        assert t.bit_length()<=W
        s=addcert(s,t,W)
    assert s==a*b
    return s
num=0; transfers=0;vec=0;integer_cert=0;signed=0
for mode in (-1,2,3,5,0):
    for _ in range(12):
        n=rng.randrange(1,6)
        bound=2 if mode==-1 else mode if mode else 8
        N=[[rng.randrange(bound) if j<i else 0 for j in range(n)] for i in range(n)]
        B=tri(N,mode)
        A,ix=aux2(N);D=tri(A,mode)
        assert [[D[ix(i)][ix(j)] for j in range(n)] for i in range(n)]==B
        # Auxiliary rows explicitly equal prefix sums of extracted original rows.
        for i in range(n):
            for j in range(n+1):
                for v in range(n):
                    assert D[i*(n+2)+j][ix(v)]==dot(N[i][:min(i,j)],[B[a][v] for a in range(min(i,j))],mode)
        Q,rec=shear(N,mode);assert Q==B
        for i in range(n):
            for j in range(i+1):
                for v in range(n):
                    assert rec[i][j][v]==add(int(i==v),dot(N[i][:j],[B[a][v] for a in range(j)],mode),mode)
        assert shearvec_aggregate(N,mode)==B
        vec+=1
        if mode!=-1:
            # For integers/fields this is actual two-sided inverse.
            T=[[int(i==j)-N[i][j] for j in range(n)] for i in range(n)]
            assert matmul(T,B,mode)==matmul(B,T,mode)==eye(n)
        num+=1
        h=5;Ms=[[[rng.randrange(bound) for _ in range(n)] for _ in range(n)] for _ in range(h)]
        shift=zeros(n*(h+1))
        for t,M in enumerate(Ms):
            for i,j in __import__('itertools').product(range(n),repeat=2):
                shift[(t+1)*n+i][t*n+j]=M[i][j]
        Bs=tri(shift,mode);P=eye(n);W=4+(h+2)*(4+n+3)
        for t,M in enumerate(Ms):
            if mode==0:
                out=zeros(n)
                for i,j in __import__('itertools').product(range(n),repeat=2):
                    val=0
                    for k in range(n):val=addcert(val,mulcert(M[i][k],P[k][j],W),W);integer_cert+=1
                    out[i][j]=val
                assert out==matmul(M,P,mode)
            P=matmul(M,P,mode)
            assert get_block(Bs,t+1,0,n)==P
            transfers+=1
# Signed conversion via literal nonnegative double block
for _ in range(24):
    n=rng.randrange(1,5)
    M=[[rng.randrange(-4,5) for _ in range(n)] for _ in range(n)]
    U=[[max(a,0) for a in r] for r in M];V=[[max(-a,0) for a in r] for r in M]
    D=[U[i]+V[i] for i in range(n)]+[V[i]+U[i] for i in range(n)]
    A=eye(n);B=eye(2*n)
    for t in range(6):
        assert [[B[i][j]-B[i][j+n] for j in range(n)] for i in range(n)]==A
        A=matmul(M,A,0);B=matmul(D,B,0);signed+=1
# Demonstrate cancellation vs OR explicitly.
M=[[1,1],[1,1]]
assert matmul(M,M,2)==zeros(2) and matmul(M,M,-1)==M
print(f"PASS sparse/dense/shear inverse or closure profiles={num}; one-hot aggregated shear vectors={vec}; inverse-block transfer prefixes={transfers}; exact binary scalar products and running sums={integer_cert}; signed double-block powers={signed}; cancellation fixture=1")
