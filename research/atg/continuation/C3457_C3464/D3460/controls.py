from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/D3348'),str(R/'C3345_C3352/A3345')]
import indexed_kernel as K
from rect import Rect,S,N
q=2
rows=[]
for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
    rows.append(N.Row(s,tuple((w[j]+a+j)%3 for j in range(5))+(2,)+tuple((j+s)%3 for j in range(5))))
E=N.serialize(rows,q,5)
C=K.IndexedKernel(E); X=Rect(C,K)
def literal(s,a,w):
    bs=X.row_bits(N.scan_index(s,a,w)); val=lambda bits:int(''.join(map(str,bits)),2)
    return N.Row(val(bs[:X.b]),tuple(val(bs[X.b+2*j:X.b+2*j+2])for j in range(6)))
ni=ap=phys=0
for Q,m in product(((),(0,),(0,1,0)),(0,3,9)):
    P=N.Machine((1,),2,X.q,literal)
    P.s=S+K.encode_core(q,K.START)
    payload=(1,)*m+(2,)+Q+(2,)
    P.tapes[1]=dict(enumerate(payload));P.head[1]=m
    for k in range(33):
        z=C.decode_core(P.s-S)
        if k<17: assert z==('core','L',('init',k))
        else: assert z==('core','L',('rew',('boundary',0)))
        P.step()
        assert P.head[1]==m and tuple(P.tapes[1].get(i,0)for i in range(len(payload)))==payload
        assert P.out==[]
    assert P.t==33 and C.decode_core(P.s-S)==('core','L',('boundary',0)) and P.head==[0,m]
    init=[2]+[0,0,1]*5+[2]
    assert [P.tapes[0].get(j,0)for j in range(17)]==init
    assert not any(v for j,v in P.tapes[0].items()if j>=17)
    ni+=1
    # At actual live macro boundary, right sweep reaches original
    # delimiter, writes new zero column, places right delimiter, and
    # rewinds to beginread; actual elapsed exactly 2*(15*(k+2)+1)+1.
    for k in range(4):
        t0=P.t; old=1+15*(k+1); new=old+15
        before=dict(P.tapes[0]);seen=False
        while True:
            z=C.decode_core(P.s-S)
            if z[0]=='core' and z[2][0]=='beginread':
                assert P.head[0]==0
                assert P.tapes[0].get(0,0)==2 and P.tapes[0].get(new,0)==2
                assert all(P.tapes[0].get(j,0)==before.get(j,0) for j in range(old))
                assert all(P.tapes[0].get(j,0)==0 for j in range(old,new))
                assert P.t-t0==2*new+1,(P.t-t0,new)
                ap+=1
                break
            P.step()
        # Complete genuine core macro to next boundary.
        for _ in range(200000):
            P.step()
            z=C.decode_core(P.s-S)
            if z[0]=='core' and z[2][0]=='boundary':break
        else:raise AssertionError('macro')
        assert P.out==[];phys+=P.t-t0
print('actual init33 endpoints',ni,'arbitrary-offset append phases',ap,'physical transitions',phys)
