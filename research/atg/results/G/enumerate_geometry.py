"""Independent exact controls. No nonstandard packages. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, product
import json
if not __debug__:
    raise RuntimeError("Enable assertions")

def describe(d,k):
    top=(1<<k)-1
    cut=[sum(bool(s&i) and bool(s&~i) for s in d) for i in range(top+1)]
    obs=[sum(bool(s&i) for s in d) for i in range(top+1)]
    # Recover by triangular subtraction, independent of inclusion-exclusion signs.
    inferred=[]
    for u in range(1,top+1):
        count=obs[-1]-obs[top^u]-sum(not(s&~u) for s in inferred)
        assert count in [0,1]
        if count: inferred.append(u)
    assert tuple(inferred)==d
    out=dict(unit_bit_support_masks=d,C=cut,H=obs,N=2**len(d))
    if k==4:
        # Cyclic ordering 1,2,3,4. Integers p,q give 2G = p + q sqrt(2).
        sides={3,6,12,9}
        values=[(0,0) if s.bit_count()==1 else (2,0) if s in sides else
                (0,2) if s.bit_count()==2 else (2,1) if s.bit_count()==3 else (4,0)
                for s in d]
        out["twice_G_square"]=[sum(t[i] for t in values) for i in range(2)]
    return out

def scan(k,singles):
    allowed=[i for i in range(1,2**k) if singles or i.bit_count()>=2]
    seen={}; sizes=Counter(); first=None; pairs=0
    for degree in range(len(allowed)+1):
        for d in combinations(allowed,degree):
            rec=describe(d,k)
            key=(degree,tuple(rec['C'][1:1<<(k-1)]))
            if sizes[key]:
                if first is None: first=[seen[key],rec]
                assert seen[key]['H']!=rec['H']
                if k==4: assert seen[key]['twice_G_square']==rec['twice_G_square']
                pairs+=sizes[key]
            else: seen[key]=rec
            sizes[key]+=1
    return dict(sites=k,singletons=singles,systems=sum(sizes.values()),
                classes=len(sizes),collision_pairs=pairs,first_minimum=first)

def verify_views(masks):
    # Joint observations from actual lists, independently of hit counts.
    views=[tuple(tuple(x for x,s in zip(w,masks) if s&(1<<i)) for i in range(4))
            for w in product(range(2),repeat=3)]
    rec=describe(masks,4)
    for u in range(16):
        assert len({tuple(v[i] for i in range(4) if u&(1<<i)) for v in views})==2**rec['H'][u]
        assert rec['C'][u]==rec['H'][u]+rec['H'][u^15]-3
    return views

def rank_mod_two(columns):
    basis={}
    for x in columns:
        while x:
            i=x.bit_length()
            if i not in basis:
                basis[i]=x
                break
            x ^= basis[i]
    return len(basis)

def intersection(views,sites):
    # Dense leg coordinates, local matrix units. Stack equations A1 T = Ai T.
    spaces=[]
    for i in sites:
        cols=[]
        for a,b in product(range(4),repeat=2):
            c=0
            for v in views:
                point=[2*x+y for x,y in v]
                if point[i]==a:
                    point[i]=b
                    c^=1<<sum(x<<(2*j) for j,x in enumerate(point))
            cols.append(c)
        assert rank_mod_two(cols)==16
        spaces.append(cols)
    joint=[sum(c<<(256*j) for j in range(len(sites)-1)) for c in spaces[0]]
    joint.extend(c<<(256*j) for j,cols in enumerate(spaces[1:]) for c in cols)
    return len(joint)-rank_mod_two(joint)

def check_actions(d):
    views=verify_views(d)
    result={}
    for r in range(2,5):
        for u in combinations(range(4),r):
            mask=sum(1<<i for i in u)
            v=intersection(views,u)
            assert v==2**(sum(s&mask==mask for s in d)+(r==2 and mask in d))
            result[str(mask)]=v
    return result

def main():
    A=(6,11,13); B=(7,9,14)
    scans=[scan(k,b) for k in range(1,5) for b in (False,True)]
    print(json.dumps(dict(scans=scans,local_action_intersection_GF2={
        "A":check_actions(A),"B":check_actions(B)}),indent=2))

if __name__=='__main__': main()
