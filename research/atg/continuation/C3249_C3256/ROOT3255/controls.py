from power3255 import *
from random import Random
rng=Random(3255)
arithmetic=fixture=projected=sols_count=0
for j in range(1,13):
    for _ in range(50):
        delta=rng.randrange(0,150)
        old=rng.randrange(1,150)+delta
        s=safe_scalar(old,delta,j)+rng.randrange(20)
        k=s+old;n=k-delta
        M,lo=bounds(n,k,s,j);arithmetic+=1
        assert M==j*s**(j-1) and lo-k**j>0
# Genuine small normalized ST equations with physically paid small power.
# This fixture verifies the linear maps; its small s is deliberately below
# the theorem threshold, and is not evidence for a large-padded gap.
R=ST.compile_system([('add',2,0,1)])
a,b,c=R.dim;s=1;j=2
w=R.witness({0:1,1:1,2:0},mul2)
shape,core,axis=P.eq_core(a,c)
V0=P.pad(R.T,R.dim,P.unpack(w,R.dim),shape,core,axis)
shape,core,axis=P.diag_core(s)
V1=P.pad(V0.T,V0.d,V0.terms,shape,core,axis)
n=V1.d[0];d=n**j
T=power_tensor(V1.T,n,j)
w=power_terms(V1.terms,j,mul2)
assert P.check(T,(d,d,d),w,mul2)
K,M=retained(n,a,c,s,j)
# Independently form exact expected merged block tensor, literal original core.
MD=(M*a,M*a,M*(c-1)+1)
Y=bytearray(MD[0]*MD[1]*MD[2])
for z in range(M):
    for i,l,h,v in P.nz(R.T,R.dim):
        h1=z*(c-1)+h if h<c-1 else MD[2]-1
        Y[((z*a+i)*MD[1]+z*a+l)*MD[2]+h1]=1
# Canonical and genuine arbitrary mixed cancellation-pair fixture.
p0=K[0][0];rm=next(i for i in range(d)if i not in set(K[0]))
mix=(tuple(int(i in (p0,rm))for i in range(d)),P.unit(d,K[1][0]),P.unit(d,K[2][0]))
for src in [w,[mix,mix]+w]:
    assert P.check(T,(d,d,d),src,mul2)
    u=project_complement(src,d,K)
    v=merge_constants(u,M,c)
    assert P.check(Y,MD,v,mul2)
    found,r=bit_extract(R,v,M)
    assert found and all(sigma[2]==(sigma[0]^sigma[1])for _,sigma in found)
    fixture+=1;projected+=len(src)-len(v);sols_count+=len(found)
    print('actual powered projection',n,j,d,'source factors',len(src),'projected',len(v),'merged matrix quotient',r,'solutions',len(found),flush=True)
print('exact padding inequalities, actual powers/mixed, removed terms, extracted solutions',arithmetic,fixture,projected,sols_count)
# Actual native SAT input with j=1. New padded base wrapper + actual literal
# lift, arbitrary retained-index projection, merged derivative extraction.
raw=N.encode_formula([])
data=base(raw,1,1);n0,D,R,W0,W1,F,s=data
assert U.guard(F,1)
v=U.lift(raw,(),data[:6])
assert U.verify(F,v,1)
n=W1.d[0]
keep,M=retained(n,R.dim[0],R.dim[2],s,1)
z=merge_constants(project_complement(P.unpack(W.unmark(v),W1.d),n,keep),M,R.dim[2])
found,r=bit_extract(R,z,M)
assert found and found[0][1][n0]==1
x=tuple(found[0][1][i]for i in range(n0))
assert N.raw_verify(raw,x)
print('actual native SAT j1 wrapper',n,len(W1.terms),'projected',len(z),'quotient',r,'Val',x,flush=True)
