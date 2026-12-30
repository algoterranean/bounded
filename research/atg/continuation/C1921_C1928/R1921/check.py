from itertools import product
import random
rng=random.Random(1921)
def val(f,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)
rounds=packs=append=tests=0
for _ in range(120):
    n=rng.randrange(2,8);roster=[]
    for i in range(n):
        f=tuple(tuple(rng.choice((-1,1))*rng.randrange(1,4) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,8)))
        roster.append(f)
    # Every fixed candidate may depend on current packed state, as actual LPV term.
    descriptors=[]
    for i in range(n):
        for w in product((0,1),repeat=3):
            descriptors.append((i,w,rng.randrange(3)))
    rng.shuffle(descriptors)
    for k in [1,5,len(descriptors)]:
        pack={}
        while True:
            rounds+=1;change=False
            for i,w,d in descriptors[:k]:
                tests+=1
                if i not in pack and val(roster[i],w) and (len(pack)>=d or k==len(descriptors)):
                    pack[i]=w;append+=1;change=True;break
            if not change:break
        assert len(pack)<=n
        assert all(val(roster[i],w) for i,w in pack.items())
        assert all(i in pack or not val(roster[i],w) or (len(pack)<d and k!=len(descriptors)) for i,w,d in descriptors[:k])
        if k==len(descriptors):
            assert set(pack)=={i for i,f in enumerate(roster) if any(val(f,w) for w in product((0,1),repeat=3))}
        packs+=1
print(f'{packs} actual fixed-point packs, {rounds} passes, {append} checked positive extensions, {tests} candidate attempts')
# Internal nonce cap: antecedent every fixed external exponent eventually fits internal degree.
cap=0
for degree in range(2,20):
    for exponent in range(1,degree+1):
        q=degree+2; F=degree**2+2
        assert degree**exponent <= (q+F+2)**degree
        cap+=1
print(f'{cap} fixed exponent/internal degree checks')
print('Toy finite raw CNFs; outer ultrapower and transfer are paper-level proofs, not finite model simulations.')
