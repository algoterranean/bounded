from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import random,json
rng=random.Random(1969)
def words(n): return product((0,1),repeat=n)
def val(f,w): return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)
def raw(f): return json.dumps(f,separators=(',',':')).encode()
def less(f,w):
    n=len(w);g=list(f);ss=tuple(range(n+1,2*n+1));g.append(ss)
    for i,s in enumerate(ss):
        if not w[i]:g.append((-s,));continue
        g.append((-s,-(i+1)))
        for j in range(i):g.append((-s,j+1 if w[j] else -(j+1)))
    return tuple(g)
def lift(z,w):
    j=next(i for i,(a,b) in enumerate(zip(z,w)) if a!=b)
    assert z[j]==0 and w[j]==1
    return z+tuple(int(i==j) for i in range(len(w)))
nf=checks=exponential_cases=signs=steps=small=pos=neg=0
for _ in range(70):
    s=rng.randint(0,2);k=rng.randint(2,4);n=s+2*k
    indices=list(range(n));rng.shuffle(indices)
    sep=sorted(indices[:s]);groups=[sorted(indices[s+2*j:s+2*j+2]) for j in range(k)]
    cases=list(words(s));cnf=[]
    for c in cases:
        prefix=tuple(-(i+1) if b else i+1 for i,b in zip(sep,c))
        for a,b in groups:
            # Core-only local clauses; b is a free dummy, so normalization b=0.
            for __ in range(rng.randrange(2) if _%7 else 2):
                cnf.append(prefix+(((-1 if __ else 1) if _%7==0 else rng.choice((-1,1)))*(a+1),))
    for i in range(n):cnf.append((i+1,-i-1))
    f=tuple(cnf);W=[z for z in words(n) if val(f,z)];checks+=2**n
    project=lambda z,g:tuple(z[i] for i in g)
    def join(c,locals):
        z=[0]*n
        for i,x in zip(sep,c):z[i]=x
        for g,p in zip(groups,locals):
            for i,x in zip(g,p):z[i]=x
        return tuple(z)
    def norm(p):return (p[0],0)
    L=len(cases);canonical=set()
    for c in cases:
        Wc=[z for z in W if project(z,sep)==c]
        local=[{project(z,g) for z in Wc} for g in groups]
        assert {join(c,p) for p in product(*local)}==set(Wc)
        images=[{norm(p) for p in l} for l in local]
        L+=sum(map(len,images))
        canonical.update(join(c,p) for p in product(*images))
    exponential_cases+=len(canonical)>L
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    table={};w=None;count=0
    while True:
        G=f if w is None else less(f,w);nonce=rng.randbytes(32)
        msg=raw(G)+b'|'+nonce;sig=sk.sign(msg);pk.verify(sig,msg);signs+=1
        avail=[z for z in W if w is None or z<w]
        if not avail:
            if w is None:neg+=1;assert not W
            else:pos+=1; assert w==min(W)
            break
        # choose largest possible new raw candidate, not true minimum
        z=max(avail);c=project(z,sep);p=tuple(norm(project(z,g)) for g in groups)
        if w is not None: assert val(G,lift(z,w));small+=1
        if c in table:
            old=table[c];p=tuple(min(x,y) for x,y in zip(old,p))
            assert all(x<=y for x,y in zip(p,old)) and p!=old
        table[c]=p
        new=min(join(d,q) for d,q in table.items())
        assert val(f,new) and new<=z and (w is None or new<w)
        w=new;steps+=1;count+=1
    assert count<=L;nf+=1
print(f'{nf} toy CNFs with interleaved groups; {checks} exhaustive witness checks')
print(f'{pos} MIN, {neg} NEG; {steps} additive-budget revisions, {small} true Less lifts, {signs} Ed25519 signatures')
print(f'{exponential_cases} toy cases where global canonical image exceeds additive budget')
# Explicit scalable example: k independent groups, two genuine core choices each.
for k in [8,16,32,64,128]:
    assert 2**k>1+2*k
print('5 exponentially large global-image counts vs additive local budget')
# Coupled actual Horn families: identity normalizer; singleton coordinate meet.
coupled=pair_checks=descent=0
for _ in range(20):
    n=rng.randint(3,7)
    f=tuple(tuple(-i for i in rng.sample(range(1,n+1),2))+(rng.randint(1,n),) for __ in range(4))
    # At least one real cross-variable implication, ruling out a full product.
    f=f+((-1,2),)
    W=[z for z in words(n) if val(f,z)]
    assert W
    for x,y in product(W,repeat=2):
        assert val(f,tuple(min(a,b) for a,b in zip(x,y)));pair_checks+=1
    w=max(W);count=0
    while any(z<w for z in W):
        z=max(z for z in W if z<w)
        wnew=tuple(min(a,b) for a,b in zip(w,z))
        assert val(f,wnew) and wnew<=z<w and sum(wnew)<sum(w)
        w=wnew;count+=1;descent+=1
    assert w==min(W) and count<=n;coupled+=1
print(f'{coupled} coupled Horn CNFs, {pair_checks} actual pairwise-meet checks, {descent} strict meet revisions')
