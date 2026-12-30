"""Generate the literal GF4 rank-n decomposition from binary pair algebra,
without a supplied extension witness, whenever the exact stratum test passes."""
from classify import *
mul4=PW.mul4
def add4(a,b):return tuple(x^y for x,y in zip(a,b))
def sc4(a,s):return tuple(mul4(x,s)for x in a)
def dot4(a,b):return xor(mul4(x,y)for x,y in zip(a,b))
def tr4(A):return tuple(zip(*A))
def mat4(A):return tuple(tuple(bits(a,len(A)))for a in A)
def mv4(A,x):return tuple(dot4(row,x)for row in A)
def mm4(A,B):return tuple(tuple(dot4(row,col)for col in tr4(B))for row in A)
def rr4(A,n):
    R=[tuple(row)for row in A if any(row)];p=[];i=0
    for j in range(n):
        k=next((k for k in range(i,len(R))if R[k][j]),None)
        if k is None:continue
        R[k],R[i]=R[i],R[k];R[i]=sc4(R[i],next(x for x in (1,2,3)if mul4(x,R[i][j])==1))
        for k in range(len(R)):
            if k!=i and R[k][j]:R[k]=add4(R[k],sc4(R[i],R[k][j]))
        p.append(j);i+=1
    return R[:i],p
def ker4(A,n):
    R,p=rr4(A,n);out=[];sp=set(p)
    for j in range(n):
        if j not in sp:
            v=[0]*n;v[j]=1
            for l,a in zip(p,R):v[l]=a[j]
            out.append(tuple(v))
    assert all(not any(mv4(A,v))for v in out)
    return out
def inv4(A):
    n=len(A);R,p=rr4([row+tuple(int(i==j)for j in range(n))for i,row in enumerate(A)],n)
    if len(p)!=n:return None
    assert all(row[:n]==tuple(int(i==j)for j in range(n))for i,row in enumerate(R))
    return tuple(row[n:]for row in R)
def joint4(L,n):
    init=[tuple(int(i==j)for i in range(n))for j in range(n)]
    gs={():init}
    for A in L:
        R={}
        for l,vs in gs.items():
            V=tr4(vs)
            for a in range(4):
                B=tr4([add4(mv4(A,x),sc4(x,a))for x in vs])
                bs=ker4(B,len(vs))
                if bs:R[l+(a,)]=[mv4(V,v)for v in bs]
        assert sum(map(len,R.values()))==n
        gs=R
    return gs
def recover4(T,n):
    status,typ=classify(T,n)
    if status!='split':return None
    M=slices(T,n);E=pair_basis(M,n)
    X=[mat4(a)for a,b in E];Y=[mat4(b)for a,b in E]
    gx,gy=joint4(X,n),joint4(Y,n);lab=sorted(gx)
    assert gx.keys()==gy.keys() and len(gx)==n and all(len(gx[k])==len(gy[k])==1 for k in lab)
    U=tr4([gx[k][0]for k in lab]);Q=tr4([gy[k][0]for k in lab]);Ui,Qi=inv4(U),inv4(Q)
    assert Ui and Qi
    C=[mm4(mm4(Ui,mat4(B)),Q)for B in M]
    assert all(B[i][j]==0 for B in C for i,j in product(range(n),repeat=2)if i!=j)
    Uc=tr4(U);W=tuple(Uc[l]+Qi[l]+tuple(B[l][l]for B in C)for l in range(n))
    assert PW.cp(T,n,W,mul4)
    return W

def main():
    cnt=0
    for T in product((0,1),repeat=8):
        if classify(T,2)[0]=='split':
            W=recover4(T,2);assert W and PW.cp(T,2,W,mul4);cnt+=1
        else:assert recover4(T,2) is None
    print('actual GF4 rank-n witnesses generated without input witness, exhaustive 2³',cnt)
    rng=Random(316707);nct=0;maxbits=0
    for n in range(1,9):
        for t in range(n//2+1):
            T=conj_tensor(canon(n-2*t,t),n,*(random_inv(n,rng)for _ in range(3)))
            W=recover4(T,n);p=PW.pack4(W)
            assert len(p)==6*n*n+1 and p[-1]==1;maxbits=max(maxbits,len(p));nct+=1
    print('actual no-witness transformed GF4 factor words',nct,'max charged bits',maxbits)
if __name__=='__main__':main()
