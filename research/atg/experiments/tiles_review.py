"""Independent replay of E11's alternative finite witnesses, without importing tiles.py."""
import json
from collections import Counter
from itertools import accumulate
from math import isqrt

exceptions = {
    4: ((0,4,0),(2,3,0)), 5: ((3,0,3),(2,5,0)), 6: ((1,7,0),(3,3,2)),
    8: ((1,11,0),(1,11,0)), 10: ((0,16,0),(4,11,2)), 11: ((3,14,2),(9,2,8)),
    14: ((1,26,0),(6,16,5)), 20: ((0,45,0),(2,44,0))
}

def standard(size, slots):
    big, medium = divmod(size-slots, 2)
    return slots-big-medium, medium, big

def certify(n):
    m = isqrt(n**3)
    if m*m<n**3:
        m+=1
    p,q=(m+1)//2,m+1-(m+1)//2
    assert p+q-1==m and (m-1)**2<n**3<=m*m
    y,z = exceptions.get(n, (standard(m,p),standard(m,q)))
    def valid(c,k):
        return min(c)>=0 and sum(c)==k and sum(i*v for i,v in enumerate(c,1))==m
    assert valid(y,p) and valid(z,q)
    area=Counter()
    if n in (7,13):
        last=[-1]*m
        for i,a in enumerate([3]*y[2]+[2]*y[1]+[1]*y[0]):
            parts=[1]+[2]*(q-1)
            if a==1:
                parts=([1]*7+[4]*3 if n==7 else [1]*16+[3]+[4]*7)
            assert len(parts)==q and sum(parts)==m
            charges=[0]+list(accumulate(2*c-1 for c in list(accumulate(parts))[:-1]))
            occ=Counter()
            for col in range(m):
                exponents=[val-2*(i+j)*col for j,val in enumerate(charges)]
                assert exponents.count(min(exponents))==1
                j=exponents.index(min(exponents))
                assert last[col]<i+j<m
                last[col]=i+j
                occ[j]+=1
            assert [occ[j] for j in range(q)]==parts
            area.update(a*b for b in parts)
    else:
        for a,c in enumerate(y,1):
            for b,d in enumerate(z,1):
                area[a*b]+=c*d
    assert sum(a*c for a,c in area.items())==m*m
    # Replay a single tile at a time. A bit mask records positive free capacities.
    free=[0]*n+[n*n]
    mask=1<<n
    for tile,supply in sorted(area.items(),reverse=True):
        high=-(1<<tile)
        for _ in range(supply):
            if not mask: break
            fits=mask & high
            cap=((fits & -fits).bit_length()-1) if fits else mask.bit_length()-1
            free[cap]-=1
            if not free[cap]:
                mask ^= 1<<cap
            new=cap-tile
            if new>0:
                free[new]+=1
                mask |= 1<<new
            else:
                free[0]+=1
    assert free==[n*n]+[0]*n, (n,free)
    return sum(area.values())

if __name__=='__main__':
    replay=[certify(i) for i in range(3,144)]
    print(json.dumps({'alternate_layouts':len(replay),'tiles':sum(replay),
                      'overrides':sorted(exceptions),'moving_rows':[7,13]},indent=2))

