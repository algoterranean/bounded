from powers import *
from random import Random
sys.path.insert(0,str(base/'C3153_C3160/G3156'))
from sliceips3156 import compile_ips,parse_packet,R,P
rng=Random(3159)
for r in (1,2):
    d=2**r;n=2*d;T=block(diag(d),tensor_power(M,2,r))
    pkt=compile_ips(T,(n,)*3,n,list(range(d+1)),d+1,d)
    assert pkt
    G,f,m,_=parse_packet(pkt,(n,)*3,n);nv,mon=R.dims_eq((n,)*3,n)
    for _ in range(3):
        x=[rng.getrandbits(m)for q in range(nv)]
        assert P.evalg(G,x+[0]*(nv+len(T)),f)==0
        assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
    ext=rank_word_power(W4,2,r,mul4)
    v=sum(diagwords(n,range(d))+tuple(embed(z,n,range(d,n))for z in ext),())
    p=R.eval_p(T,mon,v,7)
    assert all(a==0 for a in p[:len(T)]) and any(a!=0 for a in p[len(T):])
    assert P.evalg(G,list(v)+p,7)==1
    assert P.evalg(G,list(v)+[0]*(len(T)+nv),7)==0
    print('amplified full IPS r',r,'side',n,'gates',len(G),'formal degree',R.syn_degree(G),'test field bits',m,'physical packet bits',len(pkt),'identity pairs',3,'actual GF4 witness lane check',1,flush=True)
