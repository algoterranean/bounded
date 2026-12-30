"""Actual finite adaptive modular query traces and historical marked raw Val controls.
Oracle fixture is not a proof about unrestricted ordinary CNF generation."""
from pathlib import Path
from random import Random
from math import prod,lcm
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
rng=Random(2607)
cnt=Counter()

def mul(a,b,c,d):
    if d==1:return ((a[0]*b[0])%c,)
    # (Z/c)[u]/(u²+u+1), including F4 and genuine mod-4 extension
    return ((a[0]*b[0]-a[1]*b[1])%c,
            (a[0]*b[1]+a[1]*b[0]-a[1]*b[1])%c)

def weight(x,point,c,d,kind):
    acc=(1,)+(0,)*(d-1)
    for i,z in enumerate(point):
        if x>>i&1:a=z
        elif kind=='mle':a=tuple(((1 if j==0 else 0)-v)%c for j,v in enumerate(z))
        else:a=(1,)+(0,)*(d-1)
        acc=mul(acc,a,c,d)
    return acc

def evalq(support,spec):
    c,d,kind,point=spec
    w=[weight(x,point,c,d,kind) for x in support]
    return tuple(sum(a[j] for a in w)%c for j in range(d))

def get_spec(rr,n,c,d,k):
    return c,d,k,tuple(tuple(rr.randrange(c) for _ in range(d)) for _ in range(n))

class Oracle:
    def __init__(self,S):self.S=set(S);self.trace=[]
    def bit(self,x):
        a=int(x in self.S);self.trace.append(('bit',x,a));return a
    def query(self,spec):a=evalq(self.S,spec);self.trace.append(('alg',spec,a));return a

def run_prefix(O,n,seed,k):
    """Actual adaptive producer/checker fixture; genuine positives checked by bit."""
    for j in range(k+1):
        rr=Random(seed+10007*j)
        # use distinct prime-power places and polynomial-paid degree 1 or 2.
        spec=get_spec(rr,n,rr.choice([2,3,4,9]),rr.choice([1,1,2]),rr.choice(['mle','moment']))
        a=O.query(spec)
        x=(rr.randrange(1<<n)+sum(a))%(1<<n)
        if O.bit(x):return j,'yes',x
        # A deterministic actual verification of a negative candidate:
        # each query is on chosen current slice, no hidden truth check.
        spec2=get_spec(rr,n,2 if j%2 else 3,1,'moment')
        b=O.query(spec2)
        if not any(a) and not any(b) and rr.randrange(3)!=0:
            return j,'no',(spec,spec2)
    return None,'invalid',None

def pv(c):
    return 2 if c in (2,4,8) else 3

def zero_block(blocks,specs,indices,p):
    """Find a nonempty zero-sum union in one primary component (fixture only)."""
    mods=[specs[i][0] for i in indices for _ in range(specs[i][1])]
    vectors=[tuple(y for i in indices for y in evalq(B,specs[i])) for B in blocks]
    zero=(0,)*len(mods);seen={zero:()}
    for j,w in enumerate(vectors):
        new={}
        for z,ls in seen.items():
            t=tuple((a+b)%c for a,b,c in zip(z,w,mods))
            if t==zero:
                return set().union(*(blocks[i] for i in ls+(j,)))
            if t not in seen and t not in new:new[t]=ls+(j,)
        seen.update(new)
    raise AssertionError("Davenport primary block bound failed")

def choose_support(trace,n):
    specs=[x for k,x,_ in trace if k=='alg']
    asked={x for k,x,_ in trace if k=='bit'}
    pp=sorted(set(pv(s[0]) for s in specs))
    ds={p:1+sum(d*(c-1) for c,d,_,_ in specs if pv(c)==p) for p in pp}
    K=prod(ds.values())
    if K+len(asked)>1<<n:return None,None
    pool=[x for x in range(1<<n) if x not in asked][:K]
    blocks=[{x} for x in pool]
    for p in pp:
        ids=[i for i,c in enumerate(specs) if pv(c[0])==p]
        D=ds[p]; assert len(blocks)%D==0
        blocks=[zero_block(blocks[i:i+D],specs,ids,p) for i in range(0,len(blocks),D)]
        for B in blocks:
            for i,spec in enumerate(specs):
                if pv(spec[0])<=p:assert not any(evalq(B,spec))
    assert len(blocks)==1 and blocks[0]
    S=blocks[0]
    assert all(not any(evalq(S,s)) for s in specs)
    assert not (S&asked)
    cnt['places_checked']+=len(specs)
    return S,pool

for t in range(240):
    n=8 if t%3 else 9
    seed=rng.randrange(1<<31);k=2
    before=Oracle(set())
    res=run_prefix(before,n,seed,k)
    if res[1]!='no':cnt['no_accept']+=1;continue
    S,pool=choose_support(before.trace,n)
    if S is None:cnt['over_budget']+=1;continue
    assert S and S<=set(pool)
    final=Oracle(S)
    replay=run_prefix(final,n,seed,res[0])
    assert replay==res and final.trace==before.trace
    # Separate witness routine only scans reconstructible first paid addresses.
    bitasked={x for tag,x,_ in final.trace if tag=='bit'}
    pool2=[x for x in range(1<<n) if x not in bitasked][:len(pool)]
    assert pool2==pool
    w=next(x for x in pool2 if final.bit(x))
    assert w in S
    cnt['recovered_accepted_false_no']+=1
    cnt['pool_bits_scanned']+=pool2.index(w)+1
    # Every separable product of already observed measurements remains zero
    # under arbitrarily larger powers; no omitted contraction assumed.
    for tag,spec,a in before.trace:
        if tag=='alg':
            b=evalq(S,spec);assert b==a
            c,d,_,_=spec
            def pw(y,e):
                out=(1,)+(0,)*(d-1)
                while e:
                    if e&1:out=mul(out,y,c,d)
                    y=mul(y,y,c,d);e//=2
                return out
            for e in [1,17,129,1024]:assert pw(a,e)==pw(b,e);cnt['tensor_power_checks']+=1
    # Exact high precision unit-weight moment. Uses the count deliberately;
    # NOT an assumed cheap contraction.
    q=(2**(n+1),1,'moment',((1,),)*n)
    assert evalq(S,q)==(len(S),) and evalq(set(),q)==(0,)
    cnt['high_precision_witness']+=1
    if cnt['native_Val_controls']<16*256 and n==8:
        # Explicit native formula of size exponential in n (finite fixture):
        # exclude each nonsupport point; actual marker semantics checked.
        F=Q.mark(N.encode_formula([[(i,1-((x>>i)&1)) for i in range(n)]
                                    for x in range(1<<n) if x not in S]))
        for x in range(1<<n):
            W=Q.mark([(x>>i)&1 for i in range(n)])
            assert Q.val(F,W)==(x in S)
            cnt['native_Val_controls']+=1
print(dict(cnt))
assert cnt['recovered_accepted_false_no']>100
assert cnt['native_Val_controls']>=256

from math import comb
def pmul(a,b,c,q):
    out=[0]*(q+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<=q:out[i+j]=(out[i+j]+x*y)%c
    return tuple(out)
def ppow(a,e,c,q):
    out=(1,)+(0,)*q
    while e:
        if e&1:out=pmul(out,a,c,q)
        a=pmul(a,a,c,q);e//=2
    return out
def factor(z,q):return (1,z)+(0,)*(q-1)
def series(S,w,c,q):
    out=(1,)+(0,)*q
    for x in S:out=pmul(out,factor(w[x]%c,q),c,q)
    return out
def primary_exp(c,q):
    p=2 if c in (2,4,8) else 3;eta=0;t=c
    while t>1:t//=p;eta+=1
    k=1
    while p**k<=q:k+=1
    return p**(eta-1+k)
def poly_zero(weights,query,indices):
    c,q=query;id=(1,)+(0,)*q
    seen={id:()}
    for x in indices:
        a=factor(weights[x]%c,q);fresh={}
        for z,s in seen.items():
            z2=pmul(z,a,c,q)
            if z2==id:return set(s+(x,))
            if z2 not in seen and z2 not in fresh:fresh[z2]=s+(x,)
        seen.update(fresh)
    raise AssertionError("No zero product")
for p,c in [(2,2),(2,4),(2,8),(3,3),(3,9)]:
    for q in range(1,7):
        e=primary_exp(c,q);ident=(1,)+(0,)*q
        for _ in range(50):
            a=(1,)+tuple(rng.randrange(c) for _ in range(q))
            assert ppow(a,e,c,q)==ident
            cnt['series_group_exponent']+=1
for case in range(120):
    c,q=rng.choice([(2,3),(3,3),(4,2),(9,2)]);e=primary_exp(c,q)
    # General Davenport bound, integer conservative variant
    K=e*(1+q*c.bit_length())
    w=[rng.randrange(c) for _ in range(K)]
    S=poly_zero(w,(c,q),range(K))
    assert S and series(S,w,c,q)==(1,)+(0,)*q
    cnt['weighted_divided_hidden_support']+=1
for n in range(80):
    for p in [2,3,5,7]:
        for j in range(5):
            assert comb(n,p**j)%p==n//(p**j)%p
            cnt['lucas_digit_controls']+=1
print(dict(cnt))
for t in range(80):
    K=12*(1+2+3+4)
    weights=[(rng.randrange(4),rng.randrange(2),rng.randrange(3)) for _ in range(K)]
    ident=(0,(1,0,0,0),(1,0,0))
    seen={ident:()};S=None
    for x,(l,u,v) in enumerate(weights):
        fresh={}
        for (a,b,c),s in seen.items():
            z=((a+l)%4,pmul(b,factor(u,3),2,3),pmul(c,factor(v,2),3,2))
            if z==ident:S=set(s+(x,));break
            if z not in seen and z not in fresh:fresh[z]=s+(x,)
        if S:break
        seen.update(fresh)
    assert S and sum(weights[x][0] for x in S)%4==0
    assert series(S,[u for _,u,_ in weights],2,3)==ident[1]
    assert series(S,[v for _,_,v in weights],3,2)==ident[2]
    cnt['mixed_linear_and_divided_preservations']+=1
print(dict(cnt))
