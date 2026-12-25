from itertools import combinations
from random import Random
from math import comb,ceil
from functools import lru_cache

def psi(t,E,h):
    return t|sum((((t>>i)&(t>>j)&1)<<k) for k,(i,j) in enumerate(E,h))
def greedy(S,D,h):
    out=[]
    for t in S:
        if all((x^t).bit_count()>2*D for x in out):out.append(t)
    assert len(out)*sum(comb(h,j) for j in range(min(h,2*D)+1))>=len(set(S))
    return out
def verify(T,h,H):
    E=[p for p in combinations(range(h),2) if p not in H]
    D=max(sum(i in e for e in H) for i in range(h))
    assert all((x^y).bit_count()>2*D for x,y in combinations(T,2))
    G=[psi(t,E,h) for t in T];seen=set()
    for x,y,z in combinations(G,3):
        w=x^y^z;assert w!=psi(w&((1<<h)-1),E,h) and w not in seen
        seen.add(w)
    return G,len(seen)
def rep(r,k):
    return [sum(((x>>j)&1)*(((1<<k)-1)<<(j*k)) for j in range(r)) for x in range(1<<r)]
def hull(P):
    base=P[0];S={0}
    for p in P:S|={x^p^base for x in S}
    return {x^base for x in S}
def opt(G,Z):
    N=len(G);safe=[]
    for m in range(1,1<<N):
        if not hull([G[i] for i in range(N) if m>>i&1])&Z:safe.append(m)
    @lru_cache(None)
    def f(m):
        if not m:return 0
        return 1+min(f(m^s) for s in safe if s&m==s and s&(m&-m))
    return f((1<<N)-1)
def main():
    rng=Random(583);tests=triples=greeds=covers=0
    for D in (1,2,3):
        k=2*D+1;r=4;h=r*k;T=rep(r,k)
        # Degree-D circulant with no need for matching extremality.
        H={tuple(sorted((i,(i+j)%h))) for i in range(h) for j in range(1,D//2+1)}
        if D%2:H|={(i,i+h//2) for i in range(h//2)}
        G,c=verify(T,h,H);tests+=1;triples+=c
        for _ in range(5):
            S=rng.sample(G,9)
            allbad={x^y^z for x,y,z in combinations(S,3)}
            for f in range(4):
                hole={S[3*i]^S[3*i+1]^S[3*i+2] for i in range(f)}
                assert opt(S,allbad-hole)==ceil((9-f)/2);covers+=1
    for _ in range(60):
        h=rng.randrange(7,14);D=rng.randrange(0,3);deg=[0]*h;H=set()
        E=list(combinations(range(h),2));rng.shuffle(E)
        for i,j in E:
            if deg[i]<D and deg[j]<D and rng.randrange(3)==0:
                H.add((i,j));deg[i]+=1;deg[j]+=1
        S=rng.sample(range(1<<h),min(120,1<<h))
        T=greedy(S,max(deg),h)
        # bound controls complete extraction; verify cap subset to bound runtime.
        _,c=verify(T[:30],h,H);tests+=1;triples+=c;greeds+=1
    print(f'sparse code layouts={tests}; unique outside-graph triple sums={triples}; greedy extraction checks={greeds}; exact cover controls={covers}')
if __name__=='__main__':main()
