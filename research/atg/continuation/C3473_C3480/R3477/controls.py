from producer import *
from random import Random
rng=Random(3477)
N=Q.N
def raw_of(f):
    return mark(N.encode_formula([tuple((abs(p)-1,p>0)for p in c)for c in f]))
small=pos=neg=lines=bits=0
for _ in range(300):
    m=rng.randrange(1,7)
    f=[tuple((1 if rng.randrange(2) else -1)*(rng.randrange(m)+1) for _ in range(rng.randrange(5)))for _ in range(rng.randrange(1,9))]
    raw=raw_of(f);db=parse_raw(raw)
    truth=any(all(any((p>0)==bool((x>>(abs(p)-1))&1)for p in c) for c in db)for x in range(1<<width(db)))
    for mode in ('backdoor','auto'):
        out,k,n=produce(raw,mode)
        assert bool(out[0])==truth
        if truth:assert N.raw_verify(raw[:-1],out[1:-1]);pos+=1
        else:
            assert check_er_native(raw,out[1:]);neg+=1
            assert not check_er_native(raw,out[1:-1])
        small+=1;lines+=n;bits+=len(out)
print('small actual signed cases',small,'positive',pos,'negative',neg,'ER records',lines,'packet bits',bits)
# Renamable-Horn, deletion-Horn backdoor arbitrarily large:
# t disjoint positive pairs, negative seed units and forced terminal
# nonlinear binary tree dual-Horn, final OR of two leaves optional conflict.
# Mixed fixed orientation ensures not merely all-positive/negative syntax.
large=biglines=bigbits=maxcover=0
for t in (2,4,8,16,32,64):
    # disjoint rules x_i or y_i or not z_i, observed x_i,y_i false
    # combine z outcomes using dual Horn binary tree; force root true for UNSAT
    base=[c for i in range(t)for c in [(3*i+1,3*i+2,-(3*i+3)),(-(3*i+1),),(-(3*i+2),)]]
    layer=[3*i+3 for i in range(t)];j=3*t+1
    while len(layer)>1:
        out=[]
        for a,b in zip(layer[::2],layer[1::2]):base.append((a,b,-j));out.append(j);j+=1
        layer=out
    for bad in (False,True):
        f=base+([(layer[0],)]if bad else [])
        raw=raw_of(f);db=parse_raw(raw)
        # disjoint positive conflict pairs give a rigorous lower bound
        assert all(frozenset((3*i+1,3*i+2))<=db[3*i]for i in range(t))
        out,k,count=produce(raw,'auto')
        assert k==0 and bool(out[0])==(not bad)
        if bad:assert check_er_native(raw,out[1:]);assert not check_er_native(raw_of(base),out[1:])
        else:assert N.raw_verify(raw[:-1],out[1:-1])
        large+=1;biglines+=count;bigbits+=len(out);maxcover=max(maxcover,t)
        if t==16 and bad:
            Path(__file__).with_name('sample.raw.bits').write_bytes(raw)
            Path(__file__).with_name('sample.er.bits').write_bytes(out[1:])
print('large renamable Horn controls',large,'ER records',biglines,'packet bits',bigbits,'deletion-Horn lower bound',maxcover)
