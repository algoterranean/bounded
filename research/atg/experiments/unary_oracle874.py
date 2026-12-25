#!/usr/bin/env python3
"""Finite controls of the diagonal and sparse stratified witness addresses."""
from itertools import product
from collections import defaultdict
import random
rng=random.Random(874)
forbidden=defaultdict(set); hidden={}; runs=[]
def test(i,m,oracle):
    # deterministic adaptive queries, including longer names and cross lengths.
    q=tuple((i*17+m*7)>>(j%5)&1 for j in range(m))
    q=''.join(map(str,q))
    log=[]
    def ask(x):
        b=oracle(x);log.append((x,b));return b
    b=ask(q)
    ask(q+str(int(b)))
    if m>1:ask(q[1:])
    ans=(q[::-1] if b else q)
    return ans,log
for m in range(1,22):
    if m>=12:
        for i in range(min(5,m-11)):
            a,log=test(i,m,lambda x: hidden.get(len(x))==x)
            for x,b in log:
                if len(x)>=m:
                    assert not b;forbidden[len(x)].add(x)
            forbidden[m].add(a)
            runs.append((i,m,a,log))
    hidden[m]=next(''.join(b) for b in product('01',repeat=m)
                   if ''.join(b) not in forbidden[m])
for i,m,a,log in runs:
    aa,ll=test(i,m,lambda x:hidden.get(len(x))==x)
    assert (a,log)==(aa,ll) and a!=hidden[m]
# Canonical tuple-address controls; unary self-delimited components suffice.
def address(i,m,j):
    t=(m+2)**(i%2+1)
    if j>t:return None
    L=(i+m+2)**(i%2+3)
    frame='1'*i+'0'+'1'*m+'0'+'1'*j+'0'
    assert len(frame)<=L and t+2<L
    return frame+'0'*(L-len(frame))
def decode(word):
    v=[];p=0
    for _ in range(3):
        q=word.index('0',p);v.append(q-p);p=q+1
    return tuple(v)
addresses=set(); count=0
for i in range(1,8):
    for m in range(1,10):
        for j in range(1,(m+2)**(i%2+1)+1):
            a=address(i,m,j)
            assert decode(a)==(i,m,j)
            assert a not in addresses;addresses.add(a);count+=1
# Exact posterior for one label conditioned on r negative guesses.
posterior_checks=0
for n in range(1,5):
    N=2**(3*n)
    for r in range(min(16,N)):
        # Draw fair bit then uniform hidden string even for zero label.
        zero=N;one=N-r
        assert zero/(zero+one)==1/(2-r/N)
        posterior_checks+=1
print(f'unary_oracle874 PASS: {len(runs)} preserved adaptive diagonal runs; {count} distinct stratified addresses; {posterior_checks} exact posterior fixtures')
