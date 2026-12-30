from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import log2
from random import Random
rng=Random(3209)

def affine(rows,b,x):
    return sum((((r&x).bit_count()&1)^((b>>i)&1))<<i for i,r in enumerate(rows))

# Exact constructible affine-key conditioning (three distinct points
# are affinely independent over F2). Labeled key, including all bias bits.
pairs=triples=conditional=0
for m in (2,3):
    N=1<<m
    keys=[(r,b) for r in product(range(N),repeat=m) for b in range(N)]
    for a,c in combinations(range(N),2):
        cnt=Counter((affine(r,b,a),affine(r,b,c)) for r,b in keys)
        assert len(cnt)==N*N and set(cnt.values())=={len(keys)//(N*N)}
        pairs+=1
        for j in range(m+1):
            v=a^c; pivot=(v&-v).bit_length()-1
            # Uniform fixed-bit row sampler: force dot(row,v)=0.
            for rr in range(N):
                folded=rr^(((rr&v).bit_count()&1)<<pivot)
                assert (folded&v).bit_count()%2==0
            cntrow=Counter(rr^(((rr&v).bit_count()&1)<<pivot) for rr in range(N))
            assert len(cntrow)==N//2 and set(cntrow.values())=={2}
            true=sum(((affine(r,b,a)^affine(r,b,c))&((1<<j)-1))==0 for r,b in keys)
            assert true*(1<<j)==len(keys)
            conditional+=1
    for a,c,d in combinations(range(N),3):
        cnt=Counter((affine(r,b,a),affine(r,b,c),affine(r,b,d)) for r,b in keys)
        assert len(cnt)==N**3 and set(cnt.values())=={len(keys)//N**3}
        triples+=1
print("exact affine pair/triple/prefix equality counts",pairs,triples,conditional)

# Same-n heavy-image inversion inequality for explicit noninjective toy maps.
# Exact finite sums, not an empirical security claim.
checked=0
for f in ((0,0,2,3),(0,1,0,1),(0,1,2,3),(2,2,2,2),
          (0,0,1,2,2,2,5,7),(0,0,0,3,3,6,6,6)):
    N=len(f);m=N.bit_length()-1
    keys=[(r,b) for r in product(range(N),repeat=m) for b in range(N)]
    counts=Counter(f)
    for j in range(m+1):
        orig=0; iv=Fraction(0)
        # A finds first distinct colliding argument, else returns target itself.
        def finder(x,r,b):
            v=affine(r,b,f[x])&((1<<j)-1)
            return next((z for z in range(N) if z!=x and (affine(r,b,f[z])&((1<<j)-1))==v),x)
        for x in range(N):
            for r,b in keys:
                z=finder(x,r,b); y=f[z]
                if y!=f[x] and counts[y]*(1<<j)*m>N:
                    orig+=1
            for y,k in counts.items():
                sel=[(r,b) for r,b in keys if ((affine(r,b,y)^affine(r,b,f[x]))&((1<<j)-1))==0]
                prob=Fraction(sum(f[finder(x,r,b)]==y for r,b in sel),len(sel))
                iv+=Fraction(k,N*N)*prob
        heavy=Fraction(orig,N*len(keys))
        assert iv*m>=heavy
        checked+=1
print("exact heavy-image challenge-weight inequalities",checked)

# Fixed input padding, candidate concatenation and rewind collision tests.
checked=0
for K in range(1,7):
    B=4; L=K*(B+1)
    # Insecure toy compression family: keys are fixed xor masks.
    keys=[[rng.randrange(1<<B) for _ in range(L-B)] for j in range(K)]
    def rolling(x,key):
        y=x&((1<<B)-1)
        for pos,k in enumerate(key,B):
            y=(((y<<1)|((x>>pos)&1))^k)&((1<<B)-1)
        return y
    def grid(x):return tuple(rolling(x,key) for key in keys)
    for _ in range(200):
        a=rng.randrange(1<<L); b=a^(1<<rng.randrange(max(1,L-B)))
        if grid(a)==grid(b):
            assert all(rolling(a,key)==rolling(b,key) for key in keys)
            checked+=1
    # Restrict trailing K-1 zeros to get one-bit shrink, without reindexing.
    assert L-(K-1)==K*B+1
print("toy equal-grid component collisions",checked)
