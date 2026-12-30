"""Tiny capped growth/padding and actual finite clause-catalog tests (not asymptotic proof)."""
from itertools import product
def E(k,x,cap):
    for _ in range(k):
        if x>=cap.bit_length():return cap
        x=1<<x
        if x>=cap:return cap
    return x
def L(k,n):
    x=n+2
    for _ in range(k):x=max(1,x.bit_length()-1)
    return x
def height(n):
    h=0;x=2
    while x<n+2:
        h+=1
        if x>=(n+2).bit_length():break
        x=1<<x
    return h
def A(n,cap):
    q=max(1,height(n)//4)
    return min(cap,max([(n+2)**2]+[E(k,(L(k,n)+2)**2,cap) for k in range(1,q+1)]))
def pad(n,r,cap):
    x=n
    for _ in range(r):
        x=A(x,cap)
        if x>=cap:return cap
    return min(cap,n*(x+1))
def find(m,r):
    lo,hi=2,m+1
    while lo<hi:
        t=(lo+hi)//2
        if pad(t,r,m+1)<m:lo=t+1
        else:hi=t
    return lo if pad(lo,r,m+1)==m else None
pads=0
for r in (0,1,2):
    for n in range(2,31):
        cap=10**40
        m=pad(n,r,cap)
        if m<cap:
            assert find(m,r)==n
            assert find(m+1,r) is None
            pads+=1
# finite concrete raw generator catalog with duplicate keys and mask of successes
wds=list(product((0,1),repeat=2))
forms=[((1,),),((-1,),),((1,),(-1,)),((2,),),((-2,),(1,))]
def val(f,w):return all(any(w[abs(i)-1]==(i>0) for i in c) for c in f)
def gen(i,n):return forms[(n*i+i)%len(forms)]
def actual(f,i,n):
    choices=wds[:min(4,1+i+n%4)]
    return next((w for w in choices if val(f,w)),None)
def solve(f,n,M):
    for i in range(M):
        if gen(i,n)==f:return actual(f,i,n)
    return None
mask=list(range(1,101));trials=0
for i in range(6):
    good=[n for n in mask if (solve(gen(i,n),n,6) is not None)==any(val(gen(i,n),w) for w in wds)]
    assert good
    mask=good
    for n in mask:
        for j in range(i+1):
            f=gen(j,n)
            assert (solve(f,n,6) is not None)==any(val(f,w) for w in wds)
            trials+=1
print(dict(exact_padding_inversions=pads,nested_catalog_checks=trials,final_mask=len(mask)))
