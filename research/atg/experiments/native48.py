"""Local controls for E48 cursor traversal and E49 anchors and emission."""
from itertools import product
calls=0
for n in range(1,7):
    L=1<<(2*n+1).bit_length()
    for r in range(n+1):
        for F in product((0,1),repeat=r):
            key=tuple(v for i in range(n) for v in (i<r,F[i] if i<r else 0))
            k=1
            got=[]
            for x in range(2,L):
                data=k<=r
                if x%2:
                    got.append(F[k-1] if data else 0)
                    k+=int(data)
                else:
                    got.append(int(data))
            assert k==r+1 and tuple(got[:2*n])==key and not any(got[2*n:])
            for shift in range(L):
                for x in range(L):
                    addr,carry=0,0
                    for j in range(L.bit_length()-1):
                        t=(x>>j&1)+(shift>>j&1)+carry
                        addr|=(t&1)<<j
                        carry=t>>1
                    assert addr==(x+shift)%L
                calls+=1
print(calls)

from itertools import product
tot=0
for m in (1,2,4,8):
    for start in range(1,2*m+1):
        for i in range(1,4*m+1):
            hits=[p for p in range(start,start+i) if p%m==0 and p-start<m]
            if i>=m: assert len(hits)==1
            assert len(hits)<=1
            tot+=1
for row in product(range(7),repeat=4):
    out=[k for k in range(1,8) if any(y>=k for y in row)]
    assert out==list(range(1,max(row)+1))
print(tot,7**4)

# L49 review
from itertools import product
count=0
for L in range(6):
    for seq in product(range(5),repeat=L):
        f=[[]]
        for z in seq:
            if not z: f.append([])
            else: f[-1].append(z)
        g=[list(dict.fromkeys(a)) for a in f]
        for assignment in product((False,True),repeat=2):
            def sat(x):
                return all(any(assignment[(z-1)//2]==bool(z%2) for z in row) for row in x)
            assert sat(f)==sat(g)
            count+=1
print(count)

# E50 prefix list compiler
from itertools import product
count=0
for g in product(range(2),repeat=4):
    for m in range(3):
        gates=[(0,0,[1]*4),(0,0,g)]
        desc=[]
        for k,(i,j,t) in enumerate(gates):
            if k>=m:i,j,t=k,k,[0,0,1,1]
            for a,b in product(range(2),repeat=2):
                desc += [(i,a),(j,b),(k,1-t[2*a+b])]
        K=len(desc)
        nxt=[]
        for i,(v,_) in enumerate(desc):
            nxt.append(next(1+(i+d)%K for d in range(1,K+1)
                            if desc[(i+d)%K][0]==v))
        assert sorted(nxt)==list(range(1,K+1))
        assert all(12+i+j+2*(2*K+1)-i-j==14+4*K
                   for i,j in enumerate(nxt,1))
        for x in product(range(2),repeat=2):
            ok=all(any(x[v]!=bit for v,bit in desc[s:s+3])
                   for s in range(0,K,3))
            assert ok==all(x[k]==t[2*x[i]+x[j]]
                           for k,(i,j,t) in enumerate(gates[:m]))
            count+=1
print(count)
