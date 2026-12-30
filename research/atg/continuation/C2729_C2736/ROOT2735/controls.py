from math import comb
from itertools import product,combinations
checks=0;systems=0
for p in [2,3,5,7]:
  for d in [1,2]:
    blocks=[]
    for coeff in product(range(p),repeat=d):
      S=frozenset((x,sum(a*x**i for i,a in enumerate(coeff))%p) for x in range(p))
      assert len(S)==p
      blocks.append(S)
    assert len(set(blocks))==p**d
    for A,B in combinations(blocks,2):
      assert len(A&B)<=d-1;checks+=1
    image=[tuple(sorted(A)[:d]) for A in blocks]
    assert len(set(image))==len(blocks)<=comb(p*p,d)<=((p*p)**d)
    systems+=1
print('actual finite field graph design overlap comparisons',checks,'exact label-capacity systems',systems)
# Exact integer bit-capacity bound checks using arbitrary valid finite set systems.
n=0
for p in range(2,21):
  for r in range(p):
    # max family of blocks under m=r+1 is all (r+1)-subsets.
    t=comb(p,r+1); s=(p-1).bit_length(); L=t.bit_length()-1
    assert 2**L<=t<=p**(r+1)<=2**(s*(r+1))
    assert L<=s*(r+1);n+=1
print('finite exact bit-label inequalities',n)
# Complement preserves agreement and mismatch counts for all functions on 4 inputs.
count=0
for f,g in product(product([0,1],repeat=4),repeat=2):
    assert sum(a==b for a,b in zip(f,g))==sum((1-a)==(1-b) for a,b in zip(f,g))
    if sum(a==b for a,b in zip(f,g))<4:assert any(a!=b for a,b in zip(f,g))
    count+=1
print('truth-table complement and disagreement controls',count)
