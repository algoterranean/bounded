from indexed_kernel import *
from itertools import product
from query_kernel import compare,QueryCompiler
from types import SimpleNamespace
# Actual source with nonconstant actions and duplicate transition rows.
def build(q,mode):
    rows=[]
    for s,a,w0,w1,w2,w3,w4 in product(range(q),range(4),*(range(3),)*5):
        if mode==0:
            if s==0:dest=1 if a==3 else 0;im=2
            else:dest=q+(w0==2) if a==0 else 1;im=0
            ac=((w0+a)%3,1,2,1,2)+(im,)+(1,2,0,2,1)
        elif mode==1:dest=q+1;ac=(1,2,1,2,1)+(0,)+(0,1,2,0,2)
        else:dest=0;ac=(0,1,2,1,2)+(2,)+(2,0,2,0,2)
        rows.append(N.Row(dest,ac))
    return N.serialize(rows,q,5)
class OrdinalMachine(IndexedKernel):
    def __init__(self,E):
        super().__init__(E);self.q=core_count(self.q0)
    @property
    def states(self):
        class Decoder:
            def __getitem__(_,i):return self.decode_core(i)
        return Decoder()
    def row(self,s,a,w):return self.ordinal_row(s,a,w[0],w[1])
    # compare expects old labels by tuple equality (RowActions equal payload).
# START's exact ordinal is zero, historical initial state 0.
assert encode_core(1,START)==0
counts=0;closure=0;windows=0;physical=0;steps=0
for q,mode in ((1,1),(2,0),(1,2)):
    E=build(q,mode);K=OrdinalMachine(E);Old=QueryKernel(E)
    assert K.encode_core(START)==0
    for rid,row in enumerate(Old.rows):
        assert source_row_window(E,q,rid)==row
        windows+=1
    # Complete block boundaries and fixed pseudorandom ordinals; all
    # 36 physical scan tuples at each selected rectangular state.
    import random
    rng=random.Random(3348+mode)
    ords={0,K.q-1};base=0
    for side in range(3):
        for _,n in names(q):
            ords.add(base);ords.add(base+n-1);base+=n
    ords.update(range(base,K.q))
    ords.update(rng.randrange(K.q)for _ in range(1000))
    for i in sorted(ords):
        z=K.decode_core(i);assert K.encode_core(z)==i
        for a,w,v in product(range(4),range(3),range(3)):
            d,act=K.step(z,a,w,v);old,oldact=Old.step(z,a,w,v)
            assert old==d and oldact==act
            rr=K.ordinal_row(i,a,w,v)
            assert rr.actions==act
            if d in SIGNS:assert rr.dest==K.q+SIGNS.index(d)
            else:
                assert K.decode_core(rr.dest)==d
                assert K.encode_core(K.decode_core(rr.dest))==rr.dest
            closure+=1
    # Additional complete ordinal round trip for one q=1 code is
    # intentionally selectable, not mandatory for quick replay.
    for meta in ((),(1,0,1,1)):
        for Q in ((),(0,),(1,0,1)):
            m,p=compare(K,Q,(1,1,0,1,0),meta,12 if mode==0 else 5)
            physical+=1;steps+=m.t
    print('rectangular mode',mode,'source q',q,'target q',K.q,'sampled rectangular labels',len(ords),flush=True)
print('actual row windows',windows,'exact rectangular row comparisons',closure,'physical macro runs',physical,'source steps',steps,flush=True)
