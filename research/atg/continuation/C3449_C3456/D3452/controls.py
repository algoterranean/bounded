from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/D3348'),str(R/'C3345_C3352/A3345')]
import indexed_kernel as K
from rect import Rect, S, N
# Compare actual compiled macro boundaries to a separate genuine source
# work-tape history, including all five encoded trit pairs and unique marks.
def source(kind):
    q=3
    rows=[]
    for s,a,w in product(range(q),range(4),product(range(3),repeat=5)):
        if kind==0: dst=s+1
        elif kind==1: dst=q+1 if s==2 else s+1
        else: dst=s
        writes=tuple((z+s+j+a)%3 for j,z in enumerate(w))
        moves=tuple((s+j+a+kind)%3 for j in range(5))
        im=(s+a+kind)%3
        rows.append(N.Row(dst,writes+(im,)+moves))
    return N.serialize(rows,q,5)
cases=macro=positions=virtual=chosen=returns=0
for kind in range(3):
    E=source(kind);Kern=K.IndexedKernel(E);X=Rect(Kern,K)
    def literal(s,a,w):
        bs=X.row_bits(N.scan_index(s,a,w));val=lambda bits:int(''.join(map(str,bits)),2)
        return N.Row(val(bs[:X.b]),tuple(val(bs[X.b+2*j:X.b+2*j+2])for j in range(6)))
    for Q in ((),(0,), (1,0,1)):
      for offset in (0,4):
        src=N.Machine(Q,5,Kern.q0,lambda s,a,w:Kern.rows[N.scan_index(s,a,w)])
        dst=N.Machine((1,),2,X.q,literal)
        dst.s=S+K.encode_core(Kern.q0,K.START)
        query=(1,)*offset+(2,)+Q+(2,)
        dst.tapes[1]=dict(enumerate(query));dst.head[1]=offset
        count=0
        while dst.s>=S and dst.s<X.q:
            z=Kern.decode_core(dst.s-S)
            if z[0]=='core' and z[2][0]=='boundary':
                assert src.s==z[2][1]
                assert dst.head[0]==0 and dst.head[1]==offset+src.h
                assert dst.tapes[0].get(0)==2
                assert dst.tapes[0].get(1+15*(count+1))==2
                for c in range(count+1):
                    for t in range(5):
                        p=1+15*c+3*t
                        hi=dst.tapes[0].get(p,0);lo=dst.tapes[0].get(p+1,0);mark=dst.tapes[0].get(p+2,0)
                        assert 2*hi+lo==src.tapes[t].get(c,0)
                        assert mark==int(c==src.head[t])
                        positions+=3
                macro+=1
                if count==4:break
            if z[0]=='core' and z[2][0]=='choose':
                a=N.read_input(Q,src.h);vw=dst.tapes[1].get(dst.head[1],0)
                assert K.QueryKernel.step(Kern,z,0,dst.tapes[0].get(dst.head[0],0),vw)
                assert z[1]==('L' if src.h==0 else 'R' if src.h==len(Q)+1 else 'D')
                assert (0 if z[1]=='L' else 3 if z[1]=='R' else vw+1)==a
                w=tuple(src.tapes[j].get(src.head[j],0)for j in range(5))
                assert z[2][2]==w
                rid=N.scan_index(src.s,a,w);d,_=Kern.step(z,0,dst.tapes[0].get(dst.head[0],0),vw)
                assert d[2][2].rid==rid
                chosen+=1;virtual+=1
                src.step();count+=1
            dst.step()
        if src.s>=src.q:
            assert dst.s==(13 if src.s==src.q else 24)
            assert dst.head==[0,offset] and not any(dst.tapes[0].values())
            assert tuple(dst.tapes[1].get(i,0)for i in range(len(query)))==query
            assert dst.out==([0] if src.s==src.q else [])
            returns+=1
        cases+=1
print('native actual source boundary cases',cases,'macro boundaries',macro,'grid positions',positions,'virtual scans',virtual,'chosen old rows',chosen,'terminal returns',returns)
