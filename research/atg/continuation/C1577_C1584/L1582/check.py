from fractions import Fraction as F
from itertools import product
# Finite explicit clocked-decision analogue, same dormant account schedule.
def word(pos):
    m=(pos+1).bit_length()-1
    return m,pos-(2**m-1)
def act(i,m):
    return i <= (m+2).bit_length()-1
def accepts(i,m,x):
    return (x+m+i)%(i+1)==0
def dC(bits):
    N=len(bits)
    if not N:return F(1)
    M=word(N-1)[0]; I=(M+2).bit_length()-1
    total=F(1,2**I)
    for i in range(1,I+1):
        cap=F(1,2**i)
        for pos,b in enumerate(bits):
            m,x=word(pos)
            if act(i,m) and accepts(i,m,x):
                cap*=2*b
        total+=cap
    return total
def dZ(bits):
    N=len(bits)
    if not N:return F(1)
    M=word(N-1)[0]
    total=F(1,2**(M+1))
    for m in range(M+1):
        cap=F(1,2**(m+1))
        lo=2**m-1; hi=min(N,lo+2**m)
        for b in bits[lo:hi]: cap*=2*(1-b)
        total+=cap
    return total
N=0
for l in range(12):
    for p in product((0,1),repeat=l):
        for d in (dC,dZ):
            assert d(p)>=0 and 2*d(p)==d(p+(0,))+d(p+(1,))
            N+=1
print('exact dyadic martingale fairness controls',N)
for m in range(1,9):
    p=(1,)*(2**m-1)+(0,)*2**m
    assert dZ(p)>=F(2**(2**m),2**(m+1))
    p=tuple(int(accepts(1,*word(i))) for i in range(2**(m+1)-1))
    cnt=sum(act(1,*[word(i)[0]]) and accepts(1,*word(i)) for i in range(len(p)))
    assert dC(p)>=F(2**cnt,2)
print('missing/all-correct account growth controls',16)
# Honest printing bound: if x_n has length between n and n^c, enumerate n≤N.
pairs={n:'1'*(n+n%4) for n in range(1,80) if n%3}
for N in range(1,60):
    want={x for x in pairs.values() if len(x)<=N}
    got={pairs[n] for n in range(1,N+1) if n in pairs and len(pairs[n])<=N}
    assert want==got
print('honest printing cutoff controls',59)
