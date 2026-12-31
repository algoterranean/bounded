"""Robust local block extraction from actual merged powered ST CP."""
from pathlib import Path
import sys
from itertools import product
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3249_C3256/ROOT3255'))
import power3255 as A
P=A.P;ST=A.ST;U=A.U
mul2=A.mul2

def budget(n,k,s,j,h):
    assert j>=1 and h>=1 and k>=n>=1 and 1<=s<k
    delta=k-n;b=k-s
    assert s>=max(1,(h*delta+1)*(j-1)*b)
    M=j*s**(j-1);N=n**j;K=k**j
    slack=K-N-M*delta
    assert 0<=slack<=M//h
    gap=N+M*(delta+1)-K
    assert gap>=M-M//h
    assert s>=b or j==1
    assert 2**j*M>=2*j*n**(j-1)
    return M,N,K,slack,gap

def merged_tensor(R,M):
    a,b,c=R.dim;d=(M*a,M*b,M*(c-1)+1)
    T=bytearray(d[0]*d[1]*d[2])
    for z in range(M):
        for i,j,h,v in P.nz(R.T,R.dim):
            zz=z*(c-1)+h if h<c-1 else d[2]-1
            T[((z*a+i)*d[1]+z*b+j)*d[2]+zz]=v
    return bytes(T),d

def embed(terms,R,M,z):
    a,b,c=R.dim;d=(M*a,M*b,M*(c-1)+1);out=[]
    for x,y,w in terms:
        aa=(0,)*(z*a)+x+(0,)*((M-z-1)*a)
        bb=(0,)*(z*b)+y+(0,)*((M-z-1)*b)
        cc=(0,)*(z*(c-1))+w[:-1]+(0,)*((M-z-1)*(c-1))+(w[-1],)
        assert (len(aa),len(bb),len(cc))==d
        out.append((aa,bb,cc))
    return out

def outer_terms(R,good,bad,M,neg):
    v=[];T,d=merged_tensor(R,M)
    V,w,cell=U.almost_witness(R,bad)
    old=P.unpack(R.witness(good,mul2),R.dim)
    assert P.check(V,R.dim,w,mul2)
    E=(P.unit(R.dim[0],cell),P.unit(R.dim[1],cell),P.unit(R.dim[2],R.dim[2]-1))
    for z in range(M):v.extend(embed(w+[E] if z in neg else old,R,M,z))
    assert P.check(T,d,v,mul2)
    return T,d,v

def invert(S):
    n=len(S);W=[sum(x<<j for j,x in enumerate(row))|(1<<(i+n))for i,row in enumerate(S)]
    for i in range(n):
        j=next((j for j in range(i,n)if W[j]>>i&1),None)
        if j is None:return None
        W[i],W[j]=W[j],W[i]
        for j in range(n):
            if i!=j and W[j]>>i&1:W[j]^=W[i]
    return [[W[i]>>(n+j)&1 for j in range(n)]for i in range(n)]
def mixing_matrix():
    for raw in product((0,1),repeat=9):
        S=[list(raw[3*i:3*i+3])for i in range(3)];V=invert(S)
        if V is not None and any(sum(S[i][j]&V[j][i] for j in range(3))==3 for i in range(3)):
            return S,V
    raise AssertionError

def addvec(V,weights):
    return tuple(sum(v[i]*w for v,w in zip(V,weights))%2 for i in range(len(V[0])))
def mix_const(terms,ix):
    S,V=mixing_matrix();r=[terms[i]for i in ix];c=r[0][2];assert all(t[2]==c for t in r)
    X=[t[0]for t in r];Y=[t[1]for t in r];out=list(terms)
    for j,i in enumerate(ix):out[i]=(addvec(X,[S[k][j]for k in range(3)]),addvec(Y,V[j]),c)
    return out,S,V

def local_nonzero_count(terms,a,c,z,M):
    n=M*a
    return sum(any(x[z*a:(z+1)*a])and any(y[z*a:(z+1)*a])and
               (any(w[z*(c-1):(z+1)*(c-1)])or bool(w[-1])) for x,y,w in terms)

def extract(R,v,M):
    good,r=A.bit_extract(R,v,M)
    m=R.dim[0]//3
    slack=r-M*2*m
    assert slack>=0 and len(good)>=M-slack
    return [i for i,_ in good],r,slack

def merged_sparse(R,M):
    a,b,c=R.dim;d=(M*a,M*b,M*(c-1)+1);T={}
    for z in range(M):
        for i,j,h,v in P.nz(R.T,R.dim):
            zz=z*(c-1)+h if h<c-1 else d[2]-1
            T[(z*a+i,z*b+j,zz)]=v
    return T,d
def sparse_check(T,d,terms):
    out={}
    for term in terms:
        if tuple(map(len,term))!=d:return False
        for i,j,h in product(*[[i for i,v in enumerate(vec)if v]for vec in term]):
            p=(i,j,h)
            if p in out:del out[p]
            else:out[p]=1
    return T==out
