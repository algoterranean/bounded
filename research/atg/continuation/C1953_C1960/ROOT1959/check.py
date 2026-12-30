"""Finite tower shell and verified toy inversion controls, not complexity hardness."""
from itertools import product
from math import isqrt
def tower(n,k):
    for _ in range(k): n=1<<n
    return n
def iter_bits(x,k):
    for _ in range(k): x=x.bit_length()
    return x
def iroot(n,q):
    lo,hi=0,n+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**q<=n:lo=mid
        else:hi=mid
    return lo
shells=0
for k in (1,2,3):
    for n in range(2,13):
        if k==3 and n>3: continue
        if k==2 and n>11: continue
        T=tower(n,k)
        for q in (1,2,3,5):
            m=iroot(T,q)
            assert m**q<=T<(m+1)**q
            b=iter_bits((m+1)**q,k)+2
            assert n<=b
            shells+=1
# Toy literal CNF preimage query from known forward table, explicit submitted prefix.
def cnf(table,y,p):
    n=len(table).bit_length()-1
    a=[((i+1) if bit else -(i+1),) for i,bit in enumerate(p)]
    for x,out in enumerate(table):
        if out!=y:
            w=tuple((x>>(n-i-1))&1 for i in range(n))
            a.append(tuple((-(i+1) if bit else i+1) for i,bit in enumerate(w)))
    return a
def sat(f,n):
    return any(all(any(w[abs(l)-1]==(l>0) for l in cl) for cl in f)
               for w in product((False,True),repeat=n))
success=queries=0
for n in range(1,5):
    table=[(x*3+1)%(2**n) for x in range(2**n)]
    candidate_solvers=[lambda f,n: False,lambda f,n: True,sat]
    for y in table:
        for dec in candidate_solvers:
            p=[]
            for i in range(n):
                bit=not dec(cnf(table,y,p+[False]),n)
                queries+=1;p.append(bool(bit))
            x=int("".join("1" if b else "0" for b in p),2)
            if table[x]==y:
                success+=1;break
        else: raise AssertionError("good code not reached")
print({"tower_shells":shells,"actual_verified_prefix_inversions":success,"toy_literal_CNF_queries":queries})
