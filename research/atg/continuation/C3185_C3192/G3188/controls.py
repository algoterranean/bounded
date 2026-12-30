from compiler3188 import *
from random import Random
rng=Random(3188)
F9=Field((1,0,1));alpha=3;minus=F9.neg(alpha)
# Eigenvectors (α,1),(-α,1), inverse of U via standard 2x2 inverse.
U=((alpha,minus),(1,1));det=F9.add(alpha,F9.neg(minus))
di=next(x for x in range(1,9)if F9.mul(det,x)==1)
V=((di,F9.mul(di,F9.neg(minus))),(F9.neg(di),F9.mul(di,alpha)))
w4=(alpha,1,V[0][0],V[0][1],1,alpha,minus,1,V[1][0],V[1][1],1,minus)
S=(1,0,0,2,0,1,1,0)
assert not any(equations(S,2,2,w4,F9)[:8])
def family(q,extra):
    n=2*q;T=[0]*(n**3);w=[]
    for l in range(q):
        a=2*l
        for i,j,h in product(range(2),repeat=3):T[((a+i)*n+a+j)*n+a+h]=S[(i*2+j)*2+h]
        for r in range(2):
            for j in range(3):
                v=[0]*n;v[a:a+2]=w4[6*r+2*j:6*r+2*j+2];w+=v
    if extra:
        v=[0]*n;v[0]=1;v[2]=2
        for i,j,h in product(range(n),repeat=3):T[(i*n+j)*n+h]=(T[(i*n+j)*n+h]+v[i]*v[j]*v[h])%3
        w+=v*3
    return T,n,n+int(extra),w,[int(i%2==0)for i in range(n)],[int(i%2==1)for i in range(n)]
cnt=0;maxbits=0
for q,extra in ((1,False),(3,True)):
    T,n,k,w,A,B=family(q,extra);meta={}
    pkt=compile_ips(T,n,k,A,B,meta);assert pkt
    nv=3*n*k;N=len(T);G,f,d=parse(pkt,2*nv+N);F=Field(f)
    e=equations(T,n,k,w,F9);assert not any(e[:N]) and any(e[N:])
    assert evalg(G,w+[0]*(N+nv),F9)==0 and evalg(G,w+e,F9)==1
    for _ in range(2 if n==2 else 1):
        x=[rng.randrange(F.q)for _ in range(nv)]
        point=trits(sum((digits(v,F.m)for v in x),()))+b'\1'
        assert evalids_paid(trits(T)+b"\1",n,b"\1"*(k+1),pkt,point);cnt+=1
    # Actual packet parse round trip and malformed physical inputs.
    assert syntax_paid(trits(T)+b"\1",n,b"\1"*(k+1),pkt)
    assert pack(G,f)==pkt and parse(pkt[:-1],2*nv+N)is None
    assert parse(bytes([3])+pkt[1:],2*nv+N)is None
    assert not evalids(T,n,k,pkt,point[:-1])
    if n==2:
        assert compile_paid(trits(T)+b'\1',n,b'\1'*(k+1),trits(A)+b'\1',trits(B)+b'\1')==pkt
        assert compile_paid(bytes([1,1])+trits(T)[2:]+b'\1',n,b'\1'*(k+1),trits(A)+b'\1',trits(B)+b'\1') is None
    maxbits=max(maxbits,len(pkt))
    print('original F3 packet',n,k,meta,'bits',len(pkt),'actual F9 common zero',flush=True)
# Actual field modulus guard rejects reducible x²−1; for every monic
# quadratic test direct root criterion vs Rabin.
for a,b in product(range(3),repeat=2):
    assert irr((a,b,1))==all((x*x+b*x+a)%3 for x in range(3))
print('actual extension identity points',cnt,'actual supplied F9 common zero 2','quadratic irreducibility checks 9','max packet bits',maxbits)
