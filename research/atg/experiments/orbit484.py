"""Finite synthetic ground-shaped controls for exact orbit-conditioned counts."""
from itertools import product
import random

def canon(labels):
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in labels)

def orbit_count(K, kinds, factors):
    # Checked path decomposition by first/last factor occurrence.
    # Bag order is explicit; term classes canonicalized in that order.
    last = {v:i for i,(scope,_) in enumerate(factors) for v in scope}
    assert set(last)==set(kinds)
    bag=[]; counts={():1}
    for i,(scope,fn) in enumerate(factors):
        for v in scope:
            if v in bag: continue
            nxt={}
            for state,c in counts.items():
                if kinds[v]=='t':
                    b=len({x for u,x in zip(bag,state) if kinds[u]=='t'})
                    vals=range(min(K,b+1))
                else: vals=(0,1)
                for x in vals:
                    nxt[state+(x,)]=c
            bag.append(v); counts=nxt
        counts={s:c for s,c in counts.items() if fn(dict(zip(bag,s)))}
        for v in list(bag):
            if last[v]!=i: continue
            idx=bag.index(v); nb=bag[:idx]+bag[idx+1:]; nxt={}
            for s,c in counts.items():
                out=list(s[:idx]+s[idx+1:]); weight=1
                if kinds[v]=='t':
                    tl=[y for u,y in zip(nb,out) if kinds[u]=='t']
                    if s[idx] not in tl: weight=K-len(set(tl))
                    cl=iter(canon(tl))
                    out=[next(cl) if kinds[u]=='t' else y for u,y in zip(nb,out)]
                key=tuple(out)
                nxt[key]=nxt.get(key,0)+weight*c
            counts=nxt; bag=nb
    assert not bag
    return counts.get((),0)

def brute(K,kinds,factors):
    names=list(kinds)
    return sum(all(fn(dict(zip(names,x))) for _,fn in factors)
               for x in product(*(range(K) if kinds[v]=='t' else (0,1) for v in names)))

def make(seed):
    rng=random.Random(seed)
    # Three input terms, three syntactic applications of the same unary
    # symbol, two predicate atoms on different input terms.
    kinds={v:'t' for v in range(6)}|{6:'p',7:'p'}
    fs=[]
    for a in range(3):
        for b in range(a+1,3):
            fs.append(((a,b,a+3,b+3),lambda d,a=a,b=b:d[a]!=d[b] or d[a+3]==d[b+3]))
    fs.append(((0,1,6,7),lambda d:d[0]!=d[1] or d[6]==d[7]))
    # Actual Boolean syntax shape, synthetic imposed formulas.
    for _ in range(rng.randrange(1,5)):
        a,b,c,d=rng.sample(range(6),4); p=rng.choice([6,7])
        mode=rng.randrange(3)
        if mode==0: fs.append(((a,b,c,d,p),lambda x,a=a,b=b,c=c,d=d,p=p:(x[a]==x[b]) or (x[c]!=x[d]) or x[p]))
        elif mode==1: fs.append(((a,b,p),lambda x,a=a,b=b,p=p:(x[a]==x[b])==bool(x[p])))
        else: fs.append(((a,b),lambda x,a=a,b=b:x[a]!=x[b]))
    rng.shuffle(fs)
    return kinds,fs

def coefficients(vals):
    from math import factorial
    def fall(k,r):
        ans=1
        for j in range(r): ans*=k-j
        return ans
    ans=[]
    for k,v in enumerate(vals,1):
        rem=v-sum(a*fall(k,r) for r,a in enumerate(ans,1))
        assert rem>=0 and rem%factorial(k)==0
        ans.append(rem//factorial(k))
    return ans

def partitions(n):
    def rec(p):
        if len(p)==n: yield tuple(p); return
        for x in range(max(p,default=-1)+2): yield from rec(p+[x])
    return rec([])

for seed in range(90):
    kinds,fs=make(seed)
    vals=[orbit_count(K,kinds,fs) for K in range(1,7)]
    for K in range(1,4): assert vals[K-1]==brute(K,kinds,fs)
    bypart=[0]*6
    for p in partitions(6):
        for bits in product((0,1),repeat=2):
            d=dict(enumerate(p+bits))
            if all(fn(d) for _,fn in fs): bypart[len(set(p))-1]+=1
    assert coefficients(vals)==bypart
# Exact join conditioned on x: y!=x and z!=x are separate children.
# Their forgotten colors need NOT be distinct across subtrees.
for K in range(1,9):
    left=right=K-1
    root=K*left*right
    assert root==sum(y!=x and z!=x for x,y,z in product(range(K), repeat=3))
assert 2*(2-1)**2==2 # both private colors necessarily coincide at K=2
print('L484 orbit finite controls 270 exhaustive labeled comparisons, 90 full partition coefficient comparisons, 8 separator join counts')
