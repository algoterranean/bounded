from selector import *
from itertools import product
import random
rng=random.Random(2588)
def sat(F,w):return all(any((w[abs(l)-1]==1)==(l>0) for l in c) for c in F)
cases=receipts=checks=0
for v in range(1,5):
 for trial in range(50):
    F=[frozenset(rng.choice([-1,1])*rng.randint(1,v) for _ in range(rng.randrange(0,4))) for j in range(rng.randrange(1,10))]
    w=width(F);W=max(2,w+1)+rng.randrange(0,4)
    H,R=lift(F,W);assert parse_raw(raw(H))==H and parse_raw(raw(R))==R
    first=next(x for x in product((0,1),repeat=W) if sat(H,x))
    yes=any(sat(F,x) for x in product((0,1),repeat=w))
    assert (first[0]==0)==yes
    for x in product((0,1),repeat=W):
        assert sat(R,x)==(x[0]==0 and sat(F,x[1:1+w]))
        checks+=1
    cases+=1
    if not yes:
        p=fixture(F,W);q=transplant(F,W,p)
        assert check_er_native(raw(F),q)
        assert not check_er_native(raw(F),q[:-1])
        receipts+=1
        if F.count(frozenset())==0 and not Path('source.raw.bits').exists():
            for n,b in [('source.raw.bits',raw(R)),('source.er.bits',p),('target.raw.bits',raw(F)),('target.er.bits',q)]:Path(n).write_bytes(b)
print('actual historical raw cases',cases,'assignment equivalence checks',checks,'native ER transported proofs',receipts)
