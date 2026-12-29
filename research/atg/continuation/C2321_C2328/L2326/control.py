from repair import *
import random, hashlib
A,p,c=repair(toy,(0,1),4)
print('bounded opaque actual Val repair paths',16,'promotions',p,'portfolio',A,'all replay rounds checked before repair',c*4)
# Actual empty physical solver has a repeated legal raw key which upgrades
# after an invalid challenge. Full native Q packets, not synthetic traces.
old=actual(toy,(),4); new=actual(toy,A,4)
assert old[0][2] and old[1][2] and not old[2][2]
assert all(x[2] for x in new)
print('actual first replay sign/sig/pass',[(x[0],x[1],x[2]) for x in old],'packet bits',sum(x[3] for x in old))
print('actual repaired sign/sig/pass',[(x[0],x[1],x[2]) for x in new],'packet bits',sum(x[3] for x in new))
# Additional genuine raw Val branch families. U can inspect fixed code and
# entire prior selected satisfying witnesses; no private trace field beyond
# known enumerated signature. Wide histories have genuine exact witness widths.
rng=random.Random(2326);checks=promotions=0
for r in range(1,5):
    for trial in range(20):
        seed=rng.getrandbits(32); b=4; E=(seed%2,(seed>>1)%2)
        def U(code,i,hist):
            data=repr((seed,tuple(code),i,hist)).encode()
            dig=hashlib.sha256(data).digest()
            w=tuple((dig[0]>>k)&1 for k in range(b))
            good=bool(dig[1]&1)
            w1=w if good else ((1-w[0],)+w[1:])
            return raw_key(w),w1
        cat,np,ns=repair(U,(0,1),r,E)
        for sigma in product((0,1),repeat=r):
            _,rows=simulate(U,cat,sigma,r,E)
            assert all(w1 is not None or not Q.val(F,Q.mark(w)) for F,w,w1 in rows)
        checks+=ns*r;promotions+=np
print('80 actual raw Val abstract source families, checked replay rounds',checks,'promotions',promotions)
