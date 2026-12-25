from itertools import combinations
from random import Random
from math import comb

def unions(L,b):
    out={0}
    for _ in range(b): out |= {u|v for u in out for v in L}
    return out

def rank(a,p):
    a=[list(row) for row in a]
    if not a:return 0
    k=0
    for j in range(len(a[0])):
        i=next((i for i in range(k,len(a)) if a[i][j]%p),None)
        if i is None:continue
        a[k],a[i]=a[i],a[k]
        v=pow(a[k][j]%p,-1,p)
        a[k]=[v*x%p for x in a[k]]
        for i in range(k+1,len(a)):
            v=a[i][j]%p
            if v:a[i]=[(x-v*y)%p for x,y in zip(a[i],a[k])]
        k+=1
        if k==len(a):break
    return k

def main():
    tests=0; mins=[]; optimal=0
    for h in range(1,7):
        pairs=[(1<<i)|(1<<j) for i,j in combinations(range(h),2)]
        triples=[sum(1<<i for i in t) for t in combinations(range(h),3)]
        target={u for u in range(1<<h) if u.bit_count()<=4}
        mn=len(pairs)
        for mask in range(1<<len(pairs)):
            selected=[e for i,e in enumerate(pairs) if mask>>i&1]
            missing=[e for i,e in enumerate(pairs) if not mask>>i&1]
            good=unions([1<<i for i in range(h)]+selected,2)==target
            if h>=4:
                deg=[sum(bool(e&(1<<i)) for e in missing) for i in range(h)]
                criterion=max(deg)<=2 and all(sum(e&t==e for e in missing)<3 for t in triples)
                assert good==criterion
                if good and len(selected)==comb(h,2)-h:
                    assert all(d==2 for d in deg); optimal+=1
            if good:mn=min(mn,len(selected))
            tests+=1
        assert mn==(comb(h,2)-h if h>=4 else int(h==3))
        mins.append(mn)
    rng=Random(535); ranks=0
    for h,d,b in [(3,2,1),(4,2,2),(5,2,2),(5,3,1),(6,2,2)]:
        pool=[u for u in range(1<<h) if 2<=u.bit_count()<=d]
        for _ in range(15):
            L=[1<<j for j in range(h)]+rng.sample(pool,rng.randrange(len(pool)+1))
            U=sorted(unions(L,b)); threshold=1<<(h-min(b*d,h))
            holes=set(rng.sample(range(1<<h),rng.randrange(threshold)))
            a=[[int(u&z==u) for u in U] for z in range(1<<h) if z not in holes]
            for p in (2,3):
                assert rank(a,p)==len(U);ranks+=1
    print(f'graph library enumeration={tests}; pair minima h=1..6={mins}; optimum degree-two omitted graphs={optimal}; rank/erasure={ranks}')
if __name__=='__main__':main()
