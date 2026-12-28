from itertools import product
from random import Random
from math import ceil,log2

gap=0
for N in range(1,101):
    for a,b in product(range(N+1),repeat=2):
        if 3*a>=2*N and 6*a<6*b+N:
            assert 2*b>N and b>0; gap+=1
        if 3*a<=N and 6*b<6*a+N:
            assert 2*b<N; gap+=1

# Exact logarithm rounding with powers of two; R=next power of 2 >= n^p.
align=0
rng=Random(1163)
for M,a,p,k in product(range(2,28), range(1,5),range(1,5),range(1,7)):
    # Large integers, no floating point in any bound.
    mn=1<<M; mx=1<<(M*k)
    K=a*(p*k+1)+1
    ns={mn,mx,rng.randrange(mn,mx+1)}
    for n in ns:
        j=(n**p-1).bit_length()
        ell=a*j
        assert M<=ell<=K*M
        align+=1

# Security scale λ=u^4 and exponent budgets without huge integer materialization.
scales=0
for u,C,k,c in product(range(1,45),range(1,6),range(1,8),range(5)):
    if C*k+c<=u:
        assert c*u+C*u*k<=u*u
        for q in range(6):
            assert ((u**4)**q)<=(u+1)**(4*q)
            scales+=1

# Finite literal-trie control: simple toy CNFs of ≤3 clauses, each
# clause is represented by its 2-variable literal mask. The trie
# stores actual satisfying assignments, not predicted answers.
def sat(cnf,w):
    return all(any(((m >> j)&1) and ((w>>(j//2))&1)==(j%2)
                   for j in range(4)) for m in cnf)
def root(): return {}
def put(t,B,V):
    for b in B:t=t.setdefault(b,{})
    t['out']=V
def get(t,B):
    for b in B:
        if b not in t:return None
        t=t[b]
    return t.get('out')
T=root();count=0
for l in range(4):
    for F in product(range(16),repeat=l):
        a=next((w for w in range(4) if sat(F,w)),None)
        B=tuple((m>>j)&1 for m in F for j in range(4))
        put(T,B,(F,a));count+=1
for l in range(4):
    for F in product(range(16),repeat=l):
        B=tuple((m>>j)&1 for m in F for j in range(4))
        G,a=get(T,B)
        assert G==F
        assert (a is None)==(not any(sat(F,w) for w in range(4)))
        assert a is None or sat(F,a)
        count+=1
print('Amplification / PRG count-gap controls:',gap)
print('Exact hard-window alignment controls:',align)
print('Key and adversary scale controls:',scales)
print('Literal-trie toy SAT controls:',count)
print('Total:',gap+align+scales+count)
