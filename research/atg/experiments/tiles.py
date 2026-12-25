"""PI-12. Finite exact-threshold certificates for 1 through 143, in integer arithmetic."""
from collections import Counter
import json
import math

def groups(m, p, width):
    count, rem = divmod(m-p, width-1)
    return [1]*(p-count-bool(rem))+([1+rem] if rem else [])+[width]*count

def pack(n, m):
    p=(m+1)//2
    q=m+1-p
    # Six small sizes need other group multiplicities in this packing.
    exception={
       4: ((0,4,0),(2,3,0)), 8: ((6,1,5),(1,11,0)),
       9: ((7,1,6),(7,1,6)), 10: ((6,4,6),(2,15,0)),
       11: ((10,0,9),(5,10,4)), 14: ((14,0,13),(9,10,8))}
    def expand(seq): return [a for a,k in enumerate(seq,1) for _ in range(k)]
    rows=(expand(exception[n][0]) if n in exception else list(reversed(groups(m,p,3))))
    assert len(rows)==p and sum(rows)==m
    tiles=Counter()
    previous=[m]*(q-1)
    for i,a in enumerate(rows):
        lengths=expand(exception[n][1]) if n in exception else groups(m,q,4 if a==1 else 2)
        assert len(lengths)==q and min(lengths)>0 and sum(lengths)==m
        from itertools import accumulate
        cuts=list(accumulate(lengths))[:-1]
        assert i+q-1<m and all(c<=d for c,d in zip(cuts,previous))
        previous=cuts
        for b in set(lengths):
            tiles[a*b]+=lengths.count(b)
    assert sum(k*v for k,v in tiles.items())==m*m
    # Best fit. A tile can be used in only one bin, with arbitrary discarded cells.
    bins=Counter({n:n*n})
    for size,count in sorted(tiles.items(),reverse=True):
        for room in list(range(size,n+1))+list(range(min(size-1,n),0,-1)):
            if not count:break
            if bins[room]==0:continue
            per=max(1,room//size)
            used=min(count,bins[room]*per)
            full,partial=divmod(used,per)
            bins[room]-=full+bool(partial)
            bins[max(0,room-per*size)]+=full
            if partial:bins[room-partial*size]+=1
            count-=used
    assert sum(bins.values())==n*n and min(bins.values())>=0
    assert bins[0]==n*n,(n,m,bins)
    return p*q

def two():
    u=[[0,8,8],[2,1,6],[4,6,4]]
    v=[[3,4,4],[9,8,6],[4,4,3]]
    bins=[[(0,1),(0,2)],[(1,1),(1,2)],[(1,0),(2,0)],[(2,1),(2,2)]]
    left,right={},{}
    assert len(set(sum(bins,[])))==8
    for label,cells in enumerate(bins):
        for y,z in cells:
            costs=[3*(u[y][x]+v[z][x])+x for x in range(3)]
            assert len(set(costs))==3
            x=costs.index(min(costs))
            assert left.setdefault((x,y),label)==right.setdefault((x,z),label)==label
    return bins

if __name__=='__main__':
    checks=[pack(n,math.isqrt(n**3-1)+1) for n in range(3,144)]
    print(json.dumps(dict(identity=1,side_two=two(),range=[3,143],cases=len(checks),tiles=sum(checks)),indent=2))
