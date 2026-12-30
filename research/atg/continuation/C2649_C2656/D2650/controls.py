from affine_compiler import *
from random import Random
rng=Random(2650);samples=0;cases=0;maxchanges=0
def make_reply(d,out,G):
    h=len(d.rows)+(3 if (G-len(d.rows))%2 else 0)
    return pad(d.clone(),out,G),h
for N,ell,G in [(16,9,24),(16,10,38),(24,12,100)]:
    replies=[]
    for _ in range(4):
        d=DAG(N);z,o=d.consts();out=d.xor(z,o)
        for j in range(rng.randrange(0,4)):out=d.neg(out)
        replies.append(make_reply(d,out,G))
    for weights in ([1,1,0,0],[2,3,1,0],[1,2,3,5],[0,0,7,0]):
        d,out,value,changes=affine_code_table(N,G,ell,replies,weights)
        assert reference_table(d,ell)==value
        p=pad(d.clone(),out,len(d.rows)+2)
        for j in [0,1,2,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(20)]]:
            assert physical(N,len(d.rows)+2,p,j)==(value>>j)&1
            samples+=1
        cases+=1;maxchanges=max(maxchanges,len(changes)-1)
# Same gate cap across three actual replies; build two distinct short replies
# and take literal weighted sum of their codes.
N=24;ell=20;G=16384
d=DAG(N);z,o=d.consts();out=d.band(z,o);p0=make_reply(d,out,G)
e=DAG(N);z,o=e.consts();out=e.band(o,o);p1=make_reply(e,out,G)
d,out,v,changes=affine_code_table(N,G,ell,[p0,p1],[1,1])
assert len(d.rows)+2<=G
p2,_=make_reply(d,out,G)
w=(N+G).bit_length()
for j in [0,1,63,127,2*w*G-1,2*w*G,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(20)]]:
    assert physical(N,G,p0[0],j)==0
    assert physical(N,G,p1[0],j)==1
    assert physical(N,G,p2,j)==(v>>j)&1
    samples+=3
print('actual affine cases',cases,'physical row samples',samples,'max small carry changes',maxchanges)
print('same budget G',G,'affine compact gates',len(d.rows),'carry changes',len(changes)-1)
