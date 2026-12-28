from fractions import Fraction as Q
from itertools import product
from random import Random
from math import log2
from collections import defaultdict
rng=Random(1646)
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
TAG=(((0,1),(0,0)),((0,0),(0,1)))
def pad(f,z):return raw(f)[:-1]+raw([TAG[b] for b in z])
def val(f,w):return all(any(w[i]==p for i,p in c) for c in f)
# Tiny actual legal negatives: empty clause plus different legal taut orders.
# Advice is a roster of these bases. The toy verified acceptance checks
# exact allowed padded instance and original empty-clause proof (not native Q).
fs=[((),)+tuple(TAG[b] for b in zs) for zs in product((0,1),repeat=4)]
pads=0
for f in fs:
    fw=raw(f)
    for z in product((0,1),repeat=3):
        g=f+tuple(TAG[b] for b in z)
        assert pad(f,z)==raw(g) and len(raw(g))==len(fw)+72
        assert all(not val(g,(w,)) for w in (0,1))
        pads+=1
# Finite hard-support controls with nonuniform rational mu; arbitrary
# randomized F-dependent prefix-free transcripts and public seed.
tail=info=coding=0
for _ in range(600):
    n=len(fs); weights=[rng.randrange(1,10) for i in range(n)]
    mu=[Q(w,sum(weights)) for w in weights]
    n_adv=12; covers=[set(rng.sample(range(n),rng.randrange(0,4))) for j in range(n_adv)]
    delta=max(sum(mu[i] for i in s) for s in covers)
    if not delta:continue
    # A genuine variable-length prefix-free tree.
    leaves=('0','10','110','1110','1111')
    m=rng.randrange(1,4)
    for r in range(3):
        lists={t:tuple(rng.sample(range(n_adv),m)) for t in leaves}
        cover={t:set().union(*(covers[j] for j in v)) for t,v in lists.items()}
        joint=defaultdict(Q); marg=defaultdict(Q); tm=defaultdict(Q)
        for i in range(n):
            tw=[rng.randrange(1,9)for t in leaves]
            for t,w in zip(leaves,tw):
                q=mu[i]*Q(w,sum(tw)); joint[i,lists[t]]+=q
                marg[lists[t]]+=q; tm[t]+=q
        p=sum(x for (i,A),x in joint.items() if any(i in covers[j] for j in A))
        q=sum(mu[i]*x for i in range(n) for A,x in marg.items() if any(i in covers[j] for j in A))
        assert q <= m*delta
        assert p<=1
        # Tail recompute individual randomized protocol probabilities.
        for b in range(5):
            # Conditional transcript law arbitrary, test extremal deterministic
            # chooser for each i: chooses covering shortest leaf if one exists.
            hits=sum(mu[i] for i in range(n) if any(i in cover[t] and len(t)<=b for t in leaves))
            assert hits<=min(Q(1),2**b*m*delta)
            tail+=1
        I=sum(float(x)*log2(float(x/(mu[i]*marg[A])))for (i,A),x in joint.items() if x)
        H=-sum(float(x)*log2(float(x))for x in tm.values() if x)
        L=sum(float(x)*len(t) for t,x in tm.items())
        assert I<=H+1e-9<=L+2e-9
        coding+=1
        if 0<q<1:
            binary=(float(p)*log2(float(p/q)) if p else 0)+(float(1-p)*log2(float((1-p)/(1-q))) if p<1 else 0)
            assert I+1e-9>=binary
            if m*delta<1:
                h2=-(float(p)*log2(float(p)) if p else 0)-(float(1-p)*log2(float(1-p)) if p<1 else 0)
                assert I+1e-9>=float(p)*log2(float(1/(m*delta)))-h2
            info+=1
print('actual negative taut padding',pads,'exact short-transcript union checks',tail,'KL binary tests',info,'entropy coding checks',coding)
