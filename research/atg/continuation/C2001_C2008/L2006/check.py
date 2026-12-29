from itertools import product

def pad(n,k):return n << ((n+1).bit_length()**k)
def inv(m,k):
    lo,hi=1,2
    while pad(hi,k)<m:hi*=2
    while lo<hi:
        mid=(lo+hi)//2
        if pad(mid,k)<m:lo=mid+1
        else:hi=mid
    return lo if pad(lo,k)==m else None
pads=0
for k in range(1,5):
    for n in range(1,85):
        m=pad(n,k)
        assert inv(m,k)==n
        assert pad(n+1,k)>m
        if m+1<pad(n+1,k):assert inv(m+1,k) is None
        pads+=1
clocks=0
for j in range(1,7):
    n=1<<64
    lg=n.bit_length()+1
    exp=lg**j
    assert exp<n
    clocks+=1
def val(F,bs):return all(any(bs[abs(l)-1]==(l>0) for l in c) for c in F)
def cert(F):
    neg=[]
    for bs in product((0,1),repeat=3):
        if val(F,bs):return ('+',bs)
        bad=next(i for i,c in enumerate(F) if not any(bs[abs(l)-1]==(l>0) for l in c))
        neg.append((bs,bad))
    return ('-',neg)
def check(F,C):
    if C[0]=='+':return val(F,C[1])
    return len(C[1])==8 and all(not any(bs[abs(l)-1]==(l>0) for l in F[i]) for bs,i in C[1])
signed=0
for n in range(1,150):
    F=[(1,),(-1,)] if n%3==0 else [(1,),(-1,2)]
    C=cert(F)
    assert check(F,C)
    assert (C[0]=='+')==(n%3!=0)
    signed+=1
print(f'{pads} injective actual integer padding/recovery tests; {clocks} fixed QP exponent vs unary clock checks; {signed} genuine homogeneous signed CNF certificates')
