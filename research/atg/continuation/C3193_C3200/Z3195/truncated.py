"""Exact original multiplication tensors of finite truncated local
algebras, monogenic transform, relative CRT, interpolation CP witness."""
from itertools import product,permutations
from functools import reduce
from math import gcd
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2];sys.path.insert(0,str(B/'C3169_C3176/Z3171'))
from interp import Field,interpolation,factors,binary_poly,pad

def localmul(K,d,s,a,b):
    f=binary_poly(d);out=[0]*(d*s)
    for i in range(s):
        for j in range(s-i):
            z=pad(K.mod(K.pmul(a[i*d:(i+1)*d],b[j*d:(j+1)*d]),f),d)
            for k,x in enumerate(z):out[(i+j)*d+k]^=x
    return tuple(out)
def basis(n,i):return tuple(int(k==i)for k in range(n))
def trans(A):return tuple(zip(*A))
def monogenic(K,d,s):
    n=d*s;f=binary_poly(d);alpha=pad(K.mod([0,1],f),d)
    z=alpha+(0,)*(n-d)
    if s>1:z=tuple(x^int(i==d)for i,x in enumerate(z))
    cols=[];u=basis(n,0)
    for i in range(n):cols.append(u);u=localmul(K,d,s,u,z)
    E=trans(cols);Einv=K.invmat(E)
    # Actual representation check on every basis pair against f^s.
    fs=reduce(K.pmul,[f]*s,[1]);assert len(fs)==n+1
    for i,j in product(range(n),repeat=2):
        got=localmul(K,d,s,cols[i],cols[j]);exp=K.mv(E,pad(K.mod([0]*(i+j)+[1],fs),n));assert got==exp
    # f(t) has residue zero and nonzero coefficient of epsilon for s>1.
    q=(0,)*n
    for t in reversed(f):q=localmul(K,d,s,q,z);q=tuple(x^(t if i==0 else 0)for i,x in enumerate(q))
    assert not any(q[:d])
    if s>1:assert any(q[d:2*d])
    return E,Einv

def component(K,d,s):
    n=d*s;E,Einv=monogenic(K,d,s)
    gs=[reduce(K.pmul,[f]*s,[1])for f in factors(K,d)]
    sizes=[len(f)-1 for f in gs];assert sum(sizes)==n
    # Quotient polynomial f^s -> product quotient f_i^s by actual CRT.
    C=trans([sum((pad(K.mod([0]*i+[1],f),len(f)-1)for f in gs),())for i in range(n)])
    Cinv=K.invmat(C);Ctrans=trans(C);EinvT=trans(Einv);W=[];off=0
    for g in gs:
        j=len(g)-1
        for x,y,z in interpolation(K,g):
            embed=lambda v:(0,)*off+v+(0,)*(n-off-j)
            W.append((K.mv(EinvT,K.mv(Ctrans,embed(x))),K.mv(EinvT,K.mv(Ctrans,embed(y))),K.mv(E,K.mv(Cinv,embed(z)))))
        off+=j
    assert len(W)==2*n-gcd(K.e,d)
    return W

def localtensor(d,s):
    K=Field(1);n=d*s
    return sum((localmul(K,d,s,basis(n,i),basis(n,j))for i,j in product(range(n),repeat=2)),())
def build(K,ds):
    n=sum(d*s for d,s in ds);T=[0]*(n**3);W=[];o=0
    for d,s in ds:
        r=d*s;X=localtensor(d,s)
        for i,j,k in product(range(r),repeat=3):T[((i+o)*n+j+o)*n+k+o]=X[(i*r+j)*r+k]
        for term in component(K,d,s):W.append(tuple((0,)*o+x+(0,)*(n-o-r)for x in term))
        o+=r
    assert len(W)==2*n-sum(gcd(K.e,d)for d,s in ds)
    return tuple(T),tuple(W)
def check(K,T,W,n):
    acc={}
    for u,v,w in W:
        for (i,a),(j,b),(h,c) in product(*[[(i,x)for i,x in enumerate(t)if x]for t in (u,v,w)]):
            key=(i*n+j)*n+h;acc[key]=acc.get(key,0)^K.mul(K.mul(a,b),c)
    assert all(acc.get(p,0)==t for p,t in enumerate(T))

# Exact all-field truncated length<=3 multiplication rank factors,
# avoiding field-size issue at q=2. m0,m1,m2,m01,m02.
def short(s):
    if s==1:return [((1,),(1,),(1,))]
    if s==2:return [((1,0),(1,0),(1,1)),((0,1),(0,1),(0,1)),((1,1),(1,1),(0,1))]
    assert s==3
    return [((1,0,0),(1,0,0),(1,1,1)),((0,1,0),(0,1,0),(0,1,1)),((0,0,1),(0,0,1),(0,0,1)),((1,1,0),(1,1,0),(0,1,0)),((1,0,1),(1,0,1),(0,0,1))]
def shortproduct(ss):
    n=sum(ss);T=[0]*(n**3);W=[];o=0
    for s in ss:
        X=localtensor(1,s)
        for i,j,k in product(range(s),repeat=3):T[((i+o)*n+j+o)*n+k+o]=X[(i*s+j)*s+k]
        for term in short(s):W.append(tuple((0,)*o+x+(0,)*(n-o-s)for x in term))
        o+=s
    return tuple(T),W

# Exact F2 determinant polynomial of generic multiplication matrix,
# monomials as tuples of variable indices, not Boolean truth-table values.
def detpoly(T,n):
    # M(h,j)=sum_i a_i T[i,j,h]
    out=set()
    for p in permutations(range(n)):
        for xs in product(*[[i for i in range(n)if T[(i*n+p[h])*n+h]]for h in range(n)]):
            m=tuple(sorted(xs))
            if m in out:out.remove(m)
            else:out.add(m)
    return out

def main():
    cnt=coord=mx=0
    for e,ds in [(3,((2,2),)),(4,((3,2),)),(2,((2,2),)),(3,((1,3),(2,2))),(4,((2,3),(3,2))),(3,((1,2),(3,1))),(2,((1,3),(1,1)))]:
        K=Field(e);n=sum(d*s for d,s in ds);T,W=build(K,ds);check(K,T,W,n)
        word=bytes((x>>j)&1 for t in W for u in t for x in u for j in range(e))+b'\x01'
        assert len(word)==3*n*len(W)*e+1;mx=max(mx,len(word));coord+=n**3;cnt+=1
        print('e',e,'components',ds,'rank',len(W),'dense bits',len(T),'paid bits',len(word))
    A,WA=shortproduct((3,1));B,WB=shortproduct((2,2));assert len(WA)==len(WB)==6
    for e in (1,2,3,4,5):
        check(Field(e),A,WA,4);check(Field(e),B,WB,4)
    da,db=detpoly(A,4),detpoly(B,4)
    assert da=={(0,0,0,3)} and db=={(0,0,2,2)}
    # A local degree2 length3: norm over base determinant polynomial
    # is (x0²+x0 x1+x1²)^3 in F2; exact permutation expansion.
    C=localtensor(2,3);dc=detpoly(C,6);N={(0,0),(0,1),(1,1)};P={()}
    for _ in range(3):
        Q=set()
        for a,b in product(P,N):
            m=tuple(sorted(a+b))
            if m in Q:Q.remove(m)
            else:Q.add(m)
        P=Q
    assert P==dc
    print('all-field rank6 collision det A',sorted(da),'det B',sorted(db),'10 actual CP checks; degree2 length3 exact determinant',sorted(dc))
    print('CRT-interpolation fixtures',cnt,'dense coordinate checks',coord,'max paid bits',mx)
if __name__=='__main__':main()
