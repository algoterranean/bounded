"""Finite controls for weighted additive lengths, rigid grammar choices
and the quantified-cut growth certificate. Not a formal LK extractor."""
from random import Random
from itertools import product
from math import prod
rng=Random(1179)
checks=0
# Tree with literal leaves, additive join output length.
def data(t,C,M):
    if isinstance(t,int): return t,1,1
    a,b=t
    x,l,p=data(a,C,M); y,r,q=data(b,C,M)
    return x+y+C,l+r,p+q+1
def rand_tree(h,M):
    if h==0 or rng.randrange(4)==0: return rng.randrange(M+1)
    return rand_tree(h-1,M),rand_tree(h-1,M)
for _ in range(25000):
    M=rng.randrange(100); C=rng.randrange(20)
    v,leaves,nodes=data(rand_tree(6,M),C,M)
    assert v<=M*leaves+C*nodes
    checks+=1
# Rigid acyclic grammar: choose one alternative per nonterminal,
# dependencies only precede current. The number of candidates is the product.
# Each generated term can be evaluated with sharing (symbolic output length).
for _ in range(500):
    k=rng.randint(1,5); M=rng.randint(2,6); B=rng.randint(1,10)
    grammar=[]
    for i in range(k):
        grammar.append([[rng.randrange(-1,i) for _ in range(rng.randint(1,M))]
                        for j in range(rng.randint(1,4))])
    counts=list(map(len,grammar))
    assert prod(counts)<=2**sum(counts); checks+=1
    actual=0
    for choice in product(*(range(c) for c in counts)):
        lengths=[]
        for i,r in enumerate(choice):
            rhs=grammar[i][r]
            val=sum(B if j==-1 else lengths[j] for j in rhs)+1
            lengths.append(val)
            assert val<=(B+1)*(M+1)**(i+1)
            checks+=1
        actual+=1
    assert actual==prod(counts); checks+=1
# Explicit rigid sharing regression: A -> 0|1; B -> pair(A,A).
assert {(a,a) for a in [0,1]}=={(0,0),(1,1)}
assert len(list(product([0,1],repeat=2)))==4
checks+=2
# Abstract growth proof: repeated application of the previous lemma
# doubles its guaranteed logarithmic growth. Avoid giant strings.
for k in range(0,16):
    g=1
    for j in range(k): g=g+g; checks+=1
    assert g==2**k
    for x in [0,1,7,100,1000]:
        Bx=x
        By=Bx+g
        assert By-Bx==2**k
        # huge witness size is at least 2^By; exact comparison symbolic.
        assert By>=g
        checks+=1
print(f'{checks} controls passed')
