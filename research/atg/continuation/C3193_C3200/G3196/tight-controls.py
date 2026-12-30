from tight3196 import *
# Import shared exact extension factor fixture builder without running tests.
from pathlib import Path
p=Path(__file__).with_name('controls.py')
exec(compile(p.read_text().split('max1=check(')[0],str(p),'exec'))
def test(p,q,s,extra):
    T,n,k,w,A,B,Fext=family(p,q,s,extra);nv=3*n*k;N=n**3;meta={}
    pkt=compile_tight(T,n,k,p,A,B,meta);assert pkt
    G,f,d=parse(pkt,2*nv+N,p,n);F=Field(p,f)
    e=equations(T,n,k,w,Fext);assert not any(e[:N])and any(e[N:])
    assert evalg(G,w+e,Fext)==1
    x=[rng.randrange(F.q)for _ in range(nv)]
    pt=encode_digits(sum((digits(v,F.m,p)for v in x),()),p)+b'\1'
    assert evalids_paid(encode_digits(T,p)+b'\1',n,b'\1'*(p+1),b'\1'*(k+1),pkt,pt)
    print('actual tight pc packet',p,n,k,meta,'bits',len(pkt),flush=True)
# Each now deliberately outside the older (2p−1)c detector threshold.
test(3,2,0,True) # n4,k5, defect rank4>3 but <=5
test(5,3,0,True) # n6,k7, defect rank6>5 but <=9
print('tight detector field identity pairs 2 and actual supplied extension common zeros 2')
# Nonidentity A with determinant 2: exact odd-sign and normalization check.
T,n,k,w,A,B,Fext=family(3,2,0,True);T=list(T)
for j,h in product(range(n),repeat=2):T[j*n+h]=2*T[j*n+h]%3
for l in range(k):w[3*n*l]=Fext.mul(2,w[3*n*l])
assert det0(slice0(T,n,A,3),3)==2
meta={};pkt=compile_tight(T,n,k,3,A,B,meta);assert pkt
G,f,d=parse(pkt,6*n*k+n**3,3,n);e=equations(T,n,k,w,Fext);assert not any(e[:n**3])
assert evalg(G,w+e,Fext)==1
F=Field(3,f);x=[rng.randrange(F.q)for _ in range(3*n*k)]
assert evalg(G,x+[0]*(3*n*k+n**3),F)==0 and evalg(G,x+equations(T,n,k,x,F),F)==1
print('tight nonidentity odd A determinant2 actual packet',len(pkt),'bits',meta['gates'],'gates')
# Same generalized packet at p=2, no legacy GF2 codec reuse. Two split
# blocks and one nonzero ground rank-one term annihilating A and B.
p=2;n=4;k=5;T=[0]*64;S0=(1,0,0,1,0,1,1,1);w4=(1,2,3,1,1,2,1,3,2,1,1,3);w=[]
for l in range(2):
    a=2*l
    for i,j,h in product(range(2),repeat=3):T[((a+i)*n+a+j)*n+a+h]=S0[(2*i+j)*2+h]
    for r in range(2):
        for j in range(3):
            v=[0]*n;v[a:a+2]=w4[6*r+2*j:6*r+2*j+2];w+=v
v=[1,0,1,0];w+=v*3
for i,j,h in product(range(n),repeat=3):T[(i*n+j)*n+h]^=v[i]*v[j]*v[h]
meta={};pkt=compile_tight(T,n,k,p,[1,0,1,0],[0,1,0,1],meta);assert pkt
G,f,d=parse(pkt,6*n*k+n**3,p,n);F4=Field(2,(1,1,1));e=equations(T,n,k,w,F4)
assert not any(e[:n**3]) and evalg(G,w+e,F4)==1
F=Field(p,f);x=[rng.randrange(F.q)for _ in range(3*n*k)]
assert evalg(G,x+[0]*(3*n*k+n**3),F)==0 and evalg(G,x+equations(T,n,k,x,F),F)==1
print('generic tight p2 actual packet',len(pkt),'bits',meta['gates'],'gates')
