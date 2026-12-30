from primeips3196 import *
from random import Random
rng=Random(3196)
def family(p,q,s,extra):
    # q copies multiplication by nonsquare δ, plus s scalar modes. A=I,
    # B block companion. Extra nonzero ground rank-one term when requested
    # has third vector e0-e2 annihilating both masks.
    δ=next(v for v in range(2,p)if pow(v,(p-1)//2,p)==p-1)
    F=Field(p,((-δ)%p,0,1));alpha=p
    n=2*q+s;T=[0]*(n**3);w=[]
    S=(((1,0),(0,1)),((0,δ),(1,0)))
    # eigenvectors (α,1),(-α,1), inverse rows of corresponding square U.
    minus=F.neg(alpha);det=F.add(alpha,F.neg(minus));di=F.power(det,F.q-2)
    U=((alpha,minus),(1,1))
    V=((di,F.mul(di,F.neg(minus))),(F.neg(di),F.mul(di,alpha)))
    small=(alpha,1,V[0][0],V[0][1],1,alpha,minus,1,V[1][0],V[1][1],1,minus)
    for l in range(q):
        a=2*l
        for i,j,h in product(range(2),repeat=3):T[((a+i)*n+a+j)*n+a+h]=S[h][i][j]
        for r in range(2):
            for j in range(3):
                v=[0]*n;v[a:a+2]=small[6*r+2*j:6*r+2*j+2];w+=v
    for j in range(2*q,n):
        T[(j*n+j)*n+j]=1;w.extend([int(i==j)for i in range(n)]*3)
    if extra:
        v=[0]*n;v[0]=1;v[2]=p-1
        for i,j,h in product(range(n),repeat=3):T[(i*n+j)*n+h]=(T[(i*n+j)*n+h]+v[i]*v[j]*v[h])%p
        w+=v*3
    return T,n,n+int(extra),w,[int(i%2==0 or i>=2*q)for i in range(n)],[int(i%2==1 and i<2*q)for i in range(n)],F
def check(p,q,s,extra,tests):
    T,n,k,w,A,B,Fext=family(p,q,s,extra);nv=3*n*k;N=n**3;meta={}
    Tw=encode_digits(T,p)+b'\1';Pw=b'\1'*(p+1);Kw=b'\1'*(k+1)
    q=compile_paid(Tw,n,Pw,Kw,encode_digits(A,p)+b'\1',encode_digits(B,p)+b'\1',meta);assert q
    G,f,d=parse(q,2*nv+N,p,n);F=Field(p,f)
    e=equations(T,n,k,w,Fext);assert not any(e[:N])and any(e[N:])
    assert evalg(G,w+[0]*(N+nv),Fext)==0 and evalg(G,w+e,Fext)==1
    for _ in range(tests):
        x=[rng.randrange(F.q)for _ in range(nv)]
        point=encode_digits(sum((digits(v,F.m,p)for v in x),()),p)+b'\1'
        assert evalids_paid(Tw,n,Pw,Kw,q,point)
    assert syntax_paid(Tw,n,Pw,Kw,q)
    assert pack(G,f,p)==q and parse(q[:-1],2*nv+N,p,n)is None
    assert parse(q,2*nv+N,p+2,n)is None
    assert not evalids_paid(Tw,n,Pw,Kw,q,point[:-1])
    assert not syntax_paid(Tw,n,b'\1'*(n+2),Kw,q)
    print('actual uniform odd-prime packet',p,n,k,meta,'bits',len(q),'supplied extension common zero',flush=True)
    return len(q)
max1=check(3,3,0,True,1)
max2=check(5,1,3,False,2)
max3=check(5,5,0,True,1)
for p in (3,5,7):
    for a,b in product(range(p),repeat=2):
        assert irr((a,b,1),p)==all((x*x+b*x+a)%p for x in range(p))
assert instance_paid(b'\1',1,b'\1'*100001,b'\1')is None
print('uniform actual point identities 4, supplied extension common zeros 3, direct quadratic Rabin checks',9+25+49,'max packet bits',max(max1,max2,max3))
