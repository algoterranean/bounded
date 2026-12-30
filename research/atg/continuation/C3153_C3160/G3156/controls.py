from sliceips3156 import *
from random import Random
rng=Random(3156)
S=(1,0,0,1,0,1,1,1)
def split(d):
    k=d+2
    T=tuple(int(i==j==h) if max(i,j,h)<d else S[(i-d)*4+(j-d)*2+h-d] if min(i,j,h)>=d else 0 for i,j,h in product(range(k),repeat=3))
    return T,k
checks=0;rows=[];maxbits=0
for d in (0,1,2,3,4):
    T,k=split(d);shape=(k,k,k)
    pkt=compile_ips(T,shape,k,list(range(d+1)),d+1,d);assert pkt
    G,f,m,_=parse_packet(pkt,shape,k);n,mon=R.dims_eq(shape,k);N=len(T)
    for _ in range(5):
        x=[rng.getrandbits(m) for j in range(n)]
        assert P.evalg(G,x+[0]*(n+N),f)==0
        assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
        checks+=1
    assert compile_ips(T,shape,k,[d],d+1,d) is None if d else True
    rows.append((d,k,len(G),R.syn_degree(G),m,len(pkt)));maxbits=max(maxbits,len(pkt))
    print('actual full split IPS',rows[-1],flush=True)
    # Original small strict S: independent exact formal sparse monomial
    # evaluation, not Boolean evaluation or random PIT.
    if d==0:assert env['env']['formal_small'](T,shape,k,pkt)==2
    # Actual supplied GF4 witness (binary factor words on diagonal, two
    # nonbinary S witnesses) confirms all coordinate errors zero, but B not.
    w=[]
    for l in range(d):w+=list(tuple(int(i==l) for i in range(k))*3)
    w4=(1,2,3,1,1,2,1,3,2,1,1,3)
    for l in range(2):
        for j in range(3):w += [0]*d+list(w4[6*l+2*j:6*l+2*j+2])
    p=R.eval_p(T,mon,w,7)
    assert all(v==0 for v in p[:N]) and any(v!=0 for v in p[N:])
    assert P.evalg(G,w+p,7)==1
    assert P.evalg(G,w+[0]*(N+n),7)==0
    # Positive instance rejection via slice guard.
    assert compile_ips(tuple(int(i==j==h)for i,j,h in product(range(k),repeat=3)),shape,k,list(range(k)),0,0) is None
print('field identity pairs',checks,'exact formal S identities 2','actual GF4 common-zero tests',len(rows),'positive guard rejects',len(rows),'max native packet bits',maxbits)
