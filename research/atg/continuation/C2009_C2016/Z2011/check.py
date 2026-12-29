"""Actual raw SAT tensor arithmetic in cyclic GF2 square-zero moment algebra."""
from pathlib import Path
import itertools,random,math
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1953_C1960/Z1955/check.py'
ns={'__file__':str(p),'__name__':'z1955_support'}
exec(p.read_text().split('for _ in range(70):')[0],ns)
a=ns['a'];rng=random.Random(2011)
S=dict(fixtures=0,prime_tests=0,coefficient_checks=0,isolated=0,recovered=0,
       false_candidates=0,contractions=0,prime_bad_bound=0,normalizer_lifts=0,
       hidden_duplicate=0,unique_target=0,arith_mismatch=0)
def count_words(F):
    n=a.width(a.parse(F))
    return [sum(b<<j for j,b in enumerate(w)) for w in itertools.product((0,1),repeat=n)
            if a.verify(F,a.mark(w))]
def primes(k):
    out=[];p=2
    while len(out)<k:
        if all(p%d for d in range(2,math.isqrt(p)+1)):out.append(p)
        p+=1
    return out
class Ring:
    def __init__(self,p,m):self.p=p;self.m=m;self.mask=(1<<p)-1;self.zero=(0,)*(1+m);self.one=(1,)+(0,)*m
    def add(self,a,b):return tuple(x^y for x,y in zip(a,b))
    def cyc(self,a,b):
        z=0
        while b:
            j=(b&-b).bit_length()-1;b^=1<<j
            z^=((a<<j)|(a>>(self.p-j)))&self.mask
        return z
    def mul(self,a,b):
        return (self.cyc(a[0],b[0]),)+tuple(self.cyc(a[0],b[i])^self.cyc(a[i],b[0]) for i in range(1,self.m+1))
    def weight(self,j,b):
        z=1<<((1<<j)%self.p) if b else 1
        v=[z]+[0]*self.m
        if b:v[j+1]=z
        return tuple(v)
def tensor(F,p):
    C=a.parse(F);m=a.width(C);R=Ring(p,m);fac=[]
    for cl in C:
        ids=tuple(sorted({v for v,b in cl}));tab={}
        for z in range(1<<len(ids)):
            tab[z]=R.one if any((z>>ids.index(v)&1)==b for v,b in cl) else R.zero
        fac.append((ids,tab))
    for j in range(m):fac.append(((j,),{0:R.weight(j,0),1:R.weight(j,1)}))
    def merge(A,B):
        x,T=A;y,U=B;V=tuple(sorted(set(x)|set(y)));W={}
        for z in range(1<<len(V)):
            i=sum((z>>V.index(v)&1)<<j for j,v in enumerate(x))
            k=sum((z>>V.index(v)&1)<<j for j,v in enumerate(y))
            W[z]=R.mul(T[i],U[k])
        S['contractions']+=1
        return V,W
    for var in range(m):
        hit=[f for f in fac if var in f[0]];fac=[f for f in fac if var not in f[0]]
        term=hit[0]
        for f in hit[1:]:term=merge(term,f)
        ids,T=term;J=tuple(v for v in ids if v!=var);U={z:R.zero for z in range(1<<len(J))}
        for z,t in T.items():
            q=sum((z>>ids.index(v)&1)<<j for j,v in enumerate(J));U[q]=R.add(U[q],t)
        fac.append((J,U))
    result=R.one
    for ids,T in fac:assert not ids;result=R.mul(result,T[0])
    return result
def recover(F,cap):
    m=a.width(a.parse(F))
    for p in primes(m*max(0,cap-1)+1):
        T=tensor(F,p);S['prime_tests']+=1
        for r in range(p):
            if T[0]>>r&1:
                W=a.mark(tuple((T[j+1]>>r)&1 for j in range(m)))
                if a.verify(F,W):S['recovered']+=1;return W
                S['false_candidates']+=1
    return None
for _ in range(90):
    m=rng.randrange(1,7);C=[]
    for j in range(rng.randrange(1,8)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(m),rng.randrange(1,min(m,3)+1))))
    C.append(((m-1,0),(m-1,1)));F=a.encode(tuple(C));W=count_words(F)
    for p in (2,3,5,7):
        T=tensor(F,p)
        for r in range(p):
            ws=[x for x in W if x%p==r]
            assert (T[0]>>r&1)==len(ws)%2
            for j in range(m):assert (T[j+1]>>r&1)==sum((x>>j)&1 for x in ws)%2
            S['coefficient_checks']+=1+m
    if W:
        x=W[0];ps=primes(m*(len(W)-1)+1)
        good=[p for p in ps if all((x-y)%p for y in W if y!=x)]
        assert good;S['prime_bad_bound']+=1
        p=good[0];T=tensor(F,p);r=x%p
        assert T[0]>>r&1
        w=a.mark(tuple(T[j+1]>>r&1 for j in range(m)))
        assert a.verify(F,w) and sum(b<<j for j,b in enumerate(w[:m]))==x;S['isolated']+=1
        z=recover(F,len(W));assert z is not None and a.verify(F,z)
    else:assert recover(F,1) is None
    S['fixtures']+=1
# Actual D1962 pure-var normalization strips exponentially many private
# choices; prime tensor counts on canonical core then genuine old Val lift.
q=here.parents[1]/'C1961_C1968/D1962/normalize.py'
nd={'__file__':str(q),'__name__':'d1962_support'}
exec(q.read_text().split('rnd=random.Random(1962);')[0],nd)
for k in (4,8,16):
    C=[((0,0),(1,1)),((0,1),(1,0))]
    C.extend(((2+i,1),) + ((0,1),) for i in range(k))
    F=a.encode(tuple(C));G,I=nd['normalize'](F);assert I is not None
    ws=count_words(G);assert len(ws)==2
    z=recover(G,2);assert z is not None
    w=nd['backward'](I,z);assert a.verify(F,w);S['normalizer_lifts']+=1
    # old assignment x0=x1=1 has all k private variables free.
    assert a.verify(F,a.mark((1,1)+(0,)*k)) and a.verify(F,a.mark((1,1)+(1,)*k))
    S['hidden_duplicate']+=1
# Concrete unique permutation target with deterministic extension wires:
# invert 4-bit triangular XOR permutation, actual CNF encodes target.
m=4
C=[]
def gatecl(ids,ok):
    return tuple(tuple((v,1-((x>>j)&1)) for j,v in enumerate(ids))
                 for x in range(1<<len(ids)) if not ok(tuple((x>>j)&1 for j in range(len(ids)))))
for target in (0,3,9,15):
    C=[((0,target&1),)]
    for j in range(1,m):
        z=m+j-1;C.extend(gatecl((j-1,j,z),lambda x:x[2]==x[0]^x[1]))
        C.append(((z,target>>j&1),))
    F=a.encode(tuple(C));assert len(count_words(F))==1
    w=recover(F,1);assert w is not None and a.verify(F,w)
    S['unique_target']+=1
# Scalar GF2 equality x^2=x is not a valid symbolic polynomial identity
# in the cyclic moment algebra. This is a real lift caveat.
R=Ring(3,1);x=(2,0);assert R.mul(x,x)!=x;S['arith_mismatch']+=1
print(S)
