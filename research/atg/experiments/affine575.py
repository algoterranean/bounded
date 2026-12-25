from itertools import combinations,product
from functools import lru_cache
from math import comb,ceil
from random import Random

def psi(t,h):
    y=t
    for j,(a,b) in enumerate(combinations(range(h),2),h):
        y|=(((t>>a)&(t>>b)&1)<<j)
    return y
def span(vs):
    S={0}
    for v in vs:S|={x^v for x in S}
    return S
def hull(points):
    if not points:return set()
    a=points[0]
    return {a^v for v in span([p^a for p in points])}
def opt(G,Z):
    n=len(G);safe=[]
    for mask in range(1,1<<n):
        pts=[G[i] for i in range(n) if mask>>i&1]
        if not hull(pts)&Z:safe.append(mask)
    @lru_cache(None)
    def f(mask):
        if not mask:return 0
        first=mask&-mask
        return 1+min(f(mask^s) for s in safe if s&first and s&mask==s)
    return f((1<<n)-1)
def main():
    count=0
    for h in range(2,7):
        G=[psi(t,h) for t in range(1<<h)]; seen=set()
        for x,y,z in combinations(G,3):
            w=x^y^z; assert w not in G and w not in seen;seen.add(w)
            t=w&((1<<h)-1);dev=(w^psi(t,h))>>h
            cols=[0]*h
            for j,(i,k) in enumerate(combinations(range(h),2)):
                if dev>>j&1:cols[i]|=1<<k;cols[k]|=1<<i
            U=span(cols);assert len(U)==4
            assert {psi(t^a,h) for a in U if a}=={x,y,z}
            count+=1
    rng=Random(575);cases=0
    G0=[psi(t,4) for t in range(16)]
    for g in range(3,10):
        for _ in range(4):
            G=rng.sample(G0,g); triple={a^b^c for a,b,c in combinations(G,3)}
            for f in range(g//3+1):
                holes={G[3*i]^G[3*i+1]^G[3*i+2] for i in range(f)}
                assert len(holes)==f
                Z=triple-holes;B=opt(G,Z)
                assert B==ceil((g-f)/2)
                u,v=divmod(g,B);assert (B-v)*comb(u,3)+v*comb(u+1,3)<=f
                cases+=1
    # Quotient check: last coordinate varies over full cosets; choose
    # arbitrary sparse good sample in 3-dimensional original space.
    qcases=0
    for _ in range(40):
        Zq=set(rng.sample(range(4),rng.randrange(1,4)))
        Z={x for x in range(8) if x%4 in Zq}
        candidates=[x for x in range(8) if x not in Z]
        G=rng.sample(candidates,rng.randrange(1,len(candidates)+1))
        assert opt(G,Z)==opt(sorted({g%4 for g in G}),Zq);qcases+=1
    print(f'triple sums/recovery={count}; sharp finite cover cases={cases}; exact saturated quotient cases={qcases}')
if __name__=='__main__':main()
