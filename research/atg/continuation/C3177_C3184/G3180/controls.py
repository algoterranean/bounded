from minorips3180 import *
from random import Random
rng=Random(3180)
from saturated3164 import mul4
def field_family(n,t):
    vs=[]
    for i in range(t):
        a=[0]*n;a[2*i]=1;a[2*i+1]=2
        b=a[:];b[2*i+1]=3
        vs.extend((a,b))
    vs.extend([list(int(i==j)for i in range(n))for j in range(2*t,n)])
    vs.append([sx(v[i]for v in vs)for i in range(n)])
    T=tuple(sx(mul4(mul4(v[i],v[j]),v[h])for v in vs)for i,j,h in product(range(n),repeat=3))
    return T,vs
def c2_family():
    # Three actual GF4 split pairs; two genuine additional nonzero binary
    # rank-one summands vanish on both selected slice combos.
    n=6;vs=[]
    for i in range(3):
        a=[0]*n;a[2*i]=1;a[2*i+1]=2
        b=a[:];b[2*i+1]=3;vs.extend((a,b))
    vs.extend(([1,0,1,0,0,0],[0,1,0,1,0,0]))
    T=tuple(sx(mul4(mul4(v[i],v[j]),v[h])for v in vs)for i,j,h in product(range(n),repeat=3))
    return T,vs
def check(T,vs,n,A,B):
    k=len(vs);assert all(v in (0,1)for v in T)
    meta={};pkt=compile_minor(T,n,k,A,B,meta);assert pkt
    G,f,m,_=S.parse_packet(pkt,(n,n,n),k);nn,mon=R.dims_eq((n,n,n),k);N=len(T)
    x4=sum((v*3 for v in vs),[])
    err=R.eval_p(T,mon,x4,7);assert not any(err[:N])and any(err[N:])
    assert P.evalg(G,x4+err,7)==1
    assert P.evalg(G,x4+[0]*(nn+N),7)==0
    for j in range(4):
        x=[rng.getrandbits(m)for _ in range(nn)]
        assert P.evalg(G,x+[0]*(nn+N),f)==0
        assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
    print('actual branch-free defect IPS',n,k,'gates',meta['gates'],'degree',meta['degree'],'field',meta['field'],'minor',meta['minor'],'packet bits',len(pkt),flush=True)
    return len(pkt)
T,vs=field_family(5,1);check(T,vs,5,[1,2,3],[0,4])
T,vs=field_family(6,2);check(T,vs,6,[0,2,4,5],[1,3])
T,vs=c2_family();check(T,vs,6,[0,2,4],[1,3,5])
assert compile_minor(T,6,9,[0,2,4],[1,3,5])is None # r>n
assert compile_minor(T,6,8,[0],[1])is None # A singular
print('actual original identities 12 supplied GF4 common zero checks 3 malformed/failed guards 2')
