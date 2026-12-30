from defectips3172 import *
from random import Random
rng=Random(3172)
from saturated3164 import mul4
def example(n,t):
    vs=[]
    for i in range(t):
        a=[0]*n;a[2*i]=1;a[2*i+1]=2
        b=a[:];b[2*i+1]=3
        vs.extend((a,b))
    vs.extend([list(int(i==j)for i in range(n))for j in range(2*t,n)])
    vs.append([sx(v[i]for v in vs)for i in range(n)])
    T=tuple(sx(mul4(mul4(v[i],v[j]),v[h])for v in vs)for i,j,h in product(range(n),repeat=3))
    assert all(a in (0,1)for a in T)
    return T,vs
def check(n,t,aslices,bslices):
    k=n+1;T,vs=example(n,t);meta={}
    pkt=compile_defect(T,n,k,aslices,bslices,meta);assert pkt
    G,f,m,_=S.parse_packet(pkt,(n,n,n),k);nn,mon=R.dims_eq((n,n,n),k);N=len(T)
    x4=sum((v*3 for v in vs),[])
    err=R.eval_p(T,mon,x4,7);assert not any(err[:N])
    assert P.evalg(G,x4+err,7)==1
    for j in range(2):
        x=[rng.getrandbits(m)for _ in range(nn)]
        assert P.evalg(G,x+[0]*(nn+N),f)==0
        assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
    print('actual defect-one identifiable IPS',n,t,'inner gate count',meta['inner_gates'],'packet bits',len(pkt),'gates',len(G),'degree',R.syn_degree(G),'field',m,'node/good/bad',meta['nodes'],meta['good'],meta['bad'],'minor',meta['minor'],flush=True)
    return len(pkt)
# Parent explicit family n5 one conjugate pair; exhaustive small search
# found A mask14 and B mask17; not a general search claim.
check(5,1,[1,2,3],[0,4])
# Parent formula n=6,t=2,d=2: A first indices0,2 plus scalar4,5,
# B second indices1,3. All n+1 GF4 vectors satisfy full-spark.
check(6,2,[0,2,4,5],[1,3])
print('native actual original field identity pairs',4,'GF4 common-zero corrected',2)
