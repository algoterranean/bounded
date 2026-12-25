from math import comb
from collections import Counter
def cat(n): return comb(2*n,n)//(n+1)
def dp(n,i,j):
    d={0:1}
    for u in range(1,n+1):
        ls=(0,1) if u<j else ((1,) if u==j else (0,))
        rs=(0,) if u<i else ((1,) if u==i else (0,1))
        nxt=Counter()
        for h,c in d.items():
            for l in ls:
                for r in rs:
                    x=h+l-r
                    if x>=0: nxt[x]+=c
        d=nxt
    return d.get(0,0)
checked=0
for n in range(1,9):
    subs=[[i+1 for i in range(n) if mask>>i&1] for mask in range(1,1<<n)]
    ct=Counter()
    for l in subs:
        for r in subs:
            if len(l)!=len(r) or any(a>b for a,b in zip(l,r)): continue
            ct[r[0],l[-1]]+=1
    assert sum(ct.values())==cat(n+1)-1 and len(ct)==n*n
    if n>=2: assert ct[1,n]==cat(n-1)
    for i in range(1,n+1):
        for j in range(1,n+1):
            assert dp(n,i,j)==ct[i,j]
            if i>=j: assert ct[i,j]==comb(n-i+j-1,j-1)
            checked+=1
print('PASS',checked,'profile fibers across n=1..8')
