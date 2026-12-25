from itertools import combinations, product
from random import Random

def rank(a,p):
    a=[list(row) for row in a]
    if not a: return 0
    i=0
    for j in range(len(a[0])):
        k=next((k for k in range(i,len(a)) if a[k][j]%p),None)
        if k is None: continue
        a[i],a[k]=a[k],a[i]
        v=pow(a[i][j]%p,-1,p)
        a[i]=[(x*v)%p for x in a[i]]
        for k in range(i+1,len(a)):
            v=a[k][j]%p
            if v: a[k]=[(x-v*y)%p for x,y in zip(a[k],a[i])]
        i+=1
        if i==len(a): break
    return i

def matrix(edges):
    rs=sorted({a for a,b in edges}); cs=sorted({b for a,b in edges})
    return [[int((a,b) in edges) for b in cs] for a in rs]

def extract(z,coords): return tuple(z[i] for i in coords)
def verify(S,h,A,p):
    X=tuple(range(h//2)); Y=tuple(range(h//2,h))
    B=tuple(i for i in range(h) if i not in A)
    XA=tuple(i for i in X if i in A); XB=tuple(i for i in X if i in B)
    YA=tuple(i for i in Y if i in A); YB=tuple(i for i in Y if i in B)
    T=set(); N=set(); blocks={}; left={}; right={}
    for z in S:
        x=extract(z,X); y=extract(z,Y)
        a=extract(z,A); b=extract(z,B)
        w=extract(z,XB+YA)
        T.add(((x,a),(y,b))); N.add((x,y))
        blocks.setdefault(w,set()).add((extract(z,XA),extract(z,YB)))
        left.setdefault(x,set()).add(extract(z,YA))
        right.setdefault(y,set()).add(extract(z,XB))
    R=rank(matrix(T),p)
    assert R==sum(rank(matrix(E),p) for E in blocks.values())
    r=len(XB)+len(YA); f=2**h-len(S)
    assert R>=2**r-f//2**(h-r)
    FD=all(len(v)==1 for v in left.values()) and all(len(v)==1 for v in right.values())
    if FD: assert R==rank(matrix(N),p)
    if f==0: assert R==2**r
    return R,FD

def main():
    checks=sharp=fd=0
    for h in (2,4):
        cube=list(product((0,1),repeat=h))
        for A0 in product((0,1),repeat=h):
            A=tuple(i for i,b in enumerate(A0) if b)
            XB=tuple(i for i in range(h//2) if i not in A)
            YA=tuple(i for i in range(h//2,h) if i in A)
            remote=XB+YA; r=len(remote)
            for f in range(min(3,len(cube))+1):
                for holes in combinations(cube,f):
                    S=set(cube)-set(holes)
                    for p in (2,3):
                        _,ok=verify(S,h,A,p); checks+=1; fd+=ok
            # sharp exact minimizer over at most f erasures, including empty.
            pats=list(product((0,1),repeat=r))
            for f in range(len(cube)+1):
                k=f//2**(h-r); bad=set(pats[:k])
                S={z for z in cube if extract(z,remote) not in bad}
                for p in (2,3):
                    v,ok=verify(S,h,A,p); assert v==2**r-k; sharp+=1; fd+=ok
    rng=Random(527); h=6; cube=list(product((0,1),repeat=h))
    for i in range(200):
        A=tuple(j for j in range(h) if rng.randrange(2))
        S=set(rng.sample(cube,rng.randrange(len(cube)+1)))
        # half of trials prune actual input to satisfy pure FD by retaining
        # the first remote pattern per x and per y (only deletions).
        if i%2==0:
            XB=tuple(j for j in range(h//2) if j not in A)
            YA=tuple(j for j in range(h//2,h) if j in A)
            l={}; r={}; filtered=set()
            for z in sorted(S):
                x=z[:h//2]; y=z[h//2:]
                a=extract(z,YA); b=extract(z,XB)
                if l.get(x,a)==a and r.get(y,b)==b:
                    l[x]=a; r[y]=b; filtered.add(z)
            S=filtered
        for p in (2,3):
            _,ok=verify(S,h,A,p); checks+=1; fd+=ok
            if i%2==0: assert ok
    print(f'crossed block identities and erasure bound={checks}; sharp min examples={sharp}; FD/equal ordinary ranks={fd}; fields=2,3')
if __name__=='__main__': main()
