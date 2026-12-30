from saturated3164 import *
from random import Random
rng=Random(3164)
def split(s,t):
    n=s+2*t;T=[0]*(n**3);w=[]
    for l in range(s):
        a=[int(i==l)for i in range(n)]
        w.extend(a*3);T[(l*n+l)*n+l]=1
    S0=(1,0,0,1,0,1,1,1);w4=(1,2,3,1,1,2,1,3,2,1,1,3)
    for h in range(t):
        i0=s+2*h
        for i,j,l in product(range(2),repeat=3):T[((i+i0)*n+j+i0)*n+l+i0]=S0[(i*2+j)*2+l]
        for l in range(2):
            for j in range(3):
                a=[0]*n;a[i0:i0+2]=w4[6*l+2*j:6*l+2*j+2];w.extend(a)
    assert cp(T,n,w,mul4)
    return n,T,w

def transform(T,n,w,mode):
    d=(n,n,n)
    T=S.env['rectangular'](T,d,mode)
    w=S.env['rect_vectors'](w,d,n,mode)
    # Deliberate GF4 term rescaling does not preserve input rank-one
    # normalization; only the actual tensor and normalized line do.
    for l in range(n):
        a=rng.choice((2,3));b=inv4(a)
        for j in range(n):
            w[3*n*l+j]=mul4(w[3*n*l+j],a)
            w[3*n*l+n+j]=mul4(w[3*n*l+n+j],b)
    return T,w
native=checks=syms=nonid=single_absent=bad=0;maxpacket=0
for s,t in ((2,0),(3,0),(4,0),(0,1),(1,1),(2,1),(0,2)):
    n,T,w=split(s,t)
    A=identity(n);A[0][1]^=1
    mode=(A,identity(n),identity(n))
    T,w=transform(T,n,w,mode);pktw=wire(w)
    assert cp(T,n,w,mul4)
    prep=prepare(T,n,pktw);assert prep
    _,N,C,piv,AA,Ai,ss,Tn=prep
    nonid+=AA!=identity(n)
    single_absent+=all(binary_inv([[T[(i*n+j)*n+h]for j in range(n)]for i in range(n)])is None for h in range(n))
    # All normalized lines/codata exactly recovered independent supplied scaling.
    oldN=set(N)
    v=w[:]
    for l in range(n):
        for j in range(n):
            v[3*n*l+j]=mul4(v[3*n*l+j],2)
            v[3*n*l+n+j]=mul4(v[3*n*l+n+j],3)
    assert cp(T,n,v,mul4)
    alt=prepare(T,n,wire(v));assert alt and set(alt[1])==oldN and alt[4]==AA
    # Permuting terms doesn't change canonical A or line set.
    rev=sum([v[3*n*l:3*n*(l+1)]for l in reversed(range(n))],[])
    alt=prepare(T,n,wire(rev));assert alt and set(alt[1])==oldN and alt[4]==AA
    r,q=compile_with_w4(T,n,pktw)
    if not t:
        assert r=='yes' and q[-1]==1 and cp(T,n,q[:-1],lambda a,b:a&b)
    else:
        assert r=='no';G,f,m,_=S.parse_packet(q,(n,n,n),n)
        nn,mon=R.dims_eq((n,n,n),n)
        for _ in range(5):
            x=[rng.getrandbits(m)for _ in range(nn)]
            assert P.evalg(G,x+[0]*(nn+len(T)),f)==0
            assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
            checks+=1
        # Same supplied GF4 witness of original (not normalized) tensor:
        # proof uses Boolean lane; coordinate errors genuinely zero.
        errors=R.eval_p(T,mon,w,7)
        assert all(v==0 for v in errors[:len(T)]) and any(v for v in errors[len(T):])
        assert P.evalg(G,w+errors,7)==1
        if n==2:syms+=S.env['env']['formal_small'](T,(n,n,n),n,q)
    native+=1;maxpacket=max(maxpacket,len(q))
    for badw in (pktw[:-1],bytes([2])+pktw[1:]):
        assert compile_with_w4(T,n,badw) is None;bad+=1
    print('actual saturated GF4 compiler',s,t,'n',n,'tag',r,'A!=I',AA!=identity(n),'A slices',ss,'output bits',len(q),flush=True)
assert nonid and single_absent
assert compile_with_w4([0]*8,2,bytes([0]*24+[1]))is None;bad+=1
assert compile_with_w4([0],10**100,bytes([1]))is None;bad+=1
print('actual supplied GF4 cases',native,'nonidentity A',nonid,'no single invertible slice',single_absent,'scale/permutation checks',2*native,'field identity pairs',checks,'exact symbolic',syms,'malformed/nonconcise rejects',bad,'max native packet bits',maxpacket)
