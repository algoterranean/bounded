from itertools import product
import random

def choice(valid,F,batch):
    return next((w for G,w in batch if G==F and valid[F,w]),None)
def reply(valid,F,batches):
    return next((choice(valid,F,b) for b in batches if any(G==F for G,w in b)),None)
def ok(valid,F,w,a):
    return valid[F,a] if a is not None else not valid[F,w]
pairs=list(product(range(2),repeat=2))
batches=[[p for i,p in enumerate(pairs) if mask>>i&1] for mask in range(16)]
count=0
for vm in range(16):
    valid={p:bool(vm>>i&1) for i,p in enumerate(pairs)}
    for b0,b1,b2 in product(batches,repeat=3):
        for F,w in b2:
            a=reply(valid,F,[b0,b1,b2])
            assert a is None or valid[F,a]
            if not ok(valid,F,w,a):
                assert a is None and valid[F,w]
                first=next(b for b in (b0,b1) if any(G==F for G,u in b))
                assert choice(valid,F,first) is None
            if not any(G==F for bc in (b0,b1) for G,u in bc):
                assert ok(valid,F,w,a)
            count+=1
# Abstract self-replay test with actual deterministic function call trees.
# Records are toy tuples (answer, first round, cost); not physical native traces.
rng=random.Random(1161)
replays=0
reversals=0
for trial in range(1200):
    v={(F,w):bool(rng.getrandbits(1)) for F,w in product(range(3),repeat=2)}
    seed=rng.randrange(1<<32)
    def learner(hist,i):
        val=seed+1009*i+sum((t[1]+1)*17+t[2]*31+(t[0] if t[0] is not None else 3) for t in hist)
        local=random.Random(val)
        return [(local.randrange(3),local.randrange(2)) for _ in range(2)]
    def run(target):
        hist=[]; cost=1
        for i in range(3):
            b=learner(hist,i); cost+=1
            if any(F==target for F,w in b):
                return choice(v,target,b),i,cost
            # All previous batch keys halt earlier, so recursive simulation
            # replays strictly shorter prefixes.
            records=[run(F) for F,w in b]
            assert all(r[1]<=i for r in records)
            hist.extend(records); cost+=sum(r[2] for r in records)
        return None,3,cost
    hist=[]; old=[]
    for i in range(3):
        b=learner(hist,i)
        records=[run(F) for F,w in b]
        assert all(r[1]<=i for r in records)
        for (F,w),r in zip(b,records):
            a=r[0]
            assert a==reply(v,F,old+[b])
            if not ok(v,F,w,a):
                assert a is None and v[F,w] and any(any(G==F for G,u in ob) for ob in old)
                reversals+=1
            replays+=1
        old.append(b);hist.extend(records)
print('Exhaustive polarity checks:',count)
print('Adaptive replay controls:',replays)
print('Observed genuine polarity reversals:',reversals)
print('Total controls:',count+replays)
# All label-prefix paths of a bounded small-label learner are flattened.
flatten=0
for trial in range(500):
    v={(F,w):bool(rng.getrandbits(1)) for F,w in product(range(4),repeat=2)}
    seed=rng.randrange(1<<32)
    def compressed_learner(labels):
        local=random.Random(seed+sum((i+1)*(j+3)*101 for i,j in enumerate(labels))+len(labels)*503)
        return [(local.randrange(4),local.randrange(4)) for _ in range(3)]
    allQ=[p for i in range(3) for labels in product(range(4),repeat=i)
          for p in compressed_learner(labels)]
    for labels in product(range(4),repeat=2):
        for i in range(3):
            for F,w in compressed_learner(labels[:i]):
                assert (F,w) in allQ
                assert ok(v,F,w,choice(v,F,allQ))
                flatten+=1
print('Compressed-history branch-cover controls:',flatten)
print('Grand total:',count+replays+flatten)
