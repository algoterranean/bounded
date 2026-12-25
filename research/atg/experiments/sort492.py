"""Finite sorting/ordered-amalgamation sanity controls, not full PV stages."""
from itertools import product
import random

def network(n):
    out=[]
    def merge(i,m,asc):
        if m<=1:return
        h=m//2
        for j in range(i,i+h):out.append((j,j+h,asc))
        merge(i,h,asc);merge(i+h,h,asc)
    def sort(i,m,asc):
        if m<=1:return
        h=m//2
        sort(i,h,True);sort(i+h,h,False);merge(i,m,asc)
    sort(0,n,True);return out

def checked(records,r):
    m=len(records);n=1
    while n<m:n*=2
    a=[(0,k,p,i) for i,(k,p) in enumerate(records)]
    a += [(1,(0,)*r,0,i) for i in range(m,n)]
    for i,j,asc in network(n):
        k1=a[i][:2];k2=a[j][:2]
        if (asc and k1>k2) or (not asc and k1<k2):a[i],a[j]=a[j],a[i]
    assert sorted(a,key=lambda z:z[3])==[(0,k,p,i) for i,(k,p) in enumerate(records)]+[(1,(0,)*r,0,i) for i in range(m,n)]
    assert all(x[:2]<=y[:2] for x,y in zip(a,a[1:]))
    adjacent=all(x[2]==y[2] or x[0] or y[0] or x[1]!=y[1] for x,y in zip(a,a[1:]))
    brute=all(k!=l or p==q for k,p in records for l,q in records)
    assert adjacent==brute
    return adjacent

# Exhaustive zero/one keys and payloads through five real records,
# including nullary cases and padding.
ex=0
for r in range(2):
    opts=list(product(list(product(range(2),repeat=r)),range(2)))
    for m in range(1,6):
        for recs in product(opts,repeat=m):checked(recs,r);ex+=1
rng=random.Random(492)
for _ in range(600):
    r=rng.randrange(5);m=rng.randrange(1,45);k=rng.randrange(1,9)
    recs=[(tuple(rng.randrange(k) for _ in range(r)),rng.randrange(k)) for _ in range(m)]
    if rng.randrange(2):
        tab={}; recs=[(a,tab.setdefault(a,b)) for a,b in recs]
    checked(recs,r)

# Ordered partitions as ordered nonempty sets of distinct term names.
def order_type(names,vals):
    return [set(t for t in names if vals[t]==v) for v in sorted({vals[t] for t in names})]
def restrict(classes,names):
    return [x & names for x in classes if x & names]
def glue(left,right):
    shared=set.union(*left)&set.union(*right)
    assert restrict(left,shared)==restrict(right,shared)
    la=[i for i,x in enumerate(left) if x&shared]
    ra=[i for i,x in enumerate(right) if x&shared]
    out=[];li=ri=0
    for i,j in zip(la,ra):
        out.extend(left[li:i]);out.extend(right[ri:j]);out.append(left[i]|right[j]);li=i+1;ri=j+1
    out.extend(left[li:]);out.extend(right[ri:])
    assert restrict(out,set.union(*left))==left
    assert restrict(out,set.union(*right))==right
    return out
for _ in range(500):
    names=list(range(18))
    l=set(rng.sample(names,rng.randrange(2,15)));r=set(rng.sample(names,rng.randrange(2,15)))
    vals={t:rng.randrange(9) for t in names}
    left=order_type(l,vals);right=order_type(r,vals)
    # Increase private-side distinct ranks harmlessly by occasionally splitting
    # a class containing no shared anchor (so private order can differ).
    common=l&r
    def split(xs):
        out=[]
        for x in xs:
            if not x&common and len(x)>1 and rng.randrange(2):out.extend({t} for t in sorted(x))
            else:out.append(x)
        return out
    glue(split(left),split(right))
print(f'L492 sort controls {ex} exhaustive records, 600 randomized records, 500 ordered-gluing pairs')
