#!/usr/bin/env python3
"""Finite controls for exact untagged cut matrix/weighted local optimization."""
import itertools, json, random
rng=random.Random(1099)
count={'rank_matrices':0,'weight_graphs':0,'sign_assignments':0,'flip_deltas':0,'marked_reads':0,'fixed_points':0,'invalid_headers':0}
def corr(n,s):
    return sum((((s>>i)^(s>>j))&1)<<(i*n+j) for i in range(n) for j in range(n))
def bit(n,w,i,j): return w>>(i*n+j)&1
def rank_ok(n,w):
    return w.bit_length()<=n*n and all(bit(n,w,i,j)==(bit(n,w,0,i)^bit(n,w,0,j)) for i in range(n) for j in range(n))
def sign(n,w,i,j): return 1-2*bit(n,w,i,j)
def minors(n,w):
    return all(sign(n,w,i,k)*sign(n,w,j,l)==sign(n,w,i,l)*sign(n,w,j,k) for i,j,k,l in itertools.product(range(n),repeat=4))
def marker(n,q,A):
    b=q.bit_length(); return (1<<(n*n*b))+sum(A[i][j]<<(b*(i*n+j)) for i in range(n) for j in range(n))
def get(q,n,a,i,j):
    b=q.bit_length(); return a>>(b*(i*n+j))&((1<<b)-1)
def cost(n,A,s): return sum(A[i][j] for i in range(n) for j in range(i+1,n) if ((s>>i)^(s>>j))&1==0)
def check(n,A,w): return rank_ok(n,w) and all(sum(A[min(i,j)][max(i,j)]*(1-2*bit(n,w,i,j)) for j in range(n) if j!=i)<=0 for i in range(n))
for n in range(1,5):
    pairs=list(itertools.combinations(range(n),2))
    for bits in range(1<<len(pairs)):
        w=sum(((bits>>k)&1)*((1<<(i*n+j))+(1<<(j*n+i))) for k,(i,j) in enumerate(pairs))
        assert rank_ok(n,w)==minors(n,w)
        count['rank_matrices']+=1
for n in range(1,6):
    for rep in range(24):
        A=[[rng.randrange(1<<rng.choice([1,4,17,80,128])) for j in range(n)] for i in range(n)]
        q=max(max(row) for row in A)+1
        a=marker(n,q,A)
        assert a.bit_length()==n*n*q.bit_length()+1
        for i,j in itertools.product(range(n),repeat=2):
            assert get(q,n,a,i,j)==A[i][j]; count['marked_reads']+=1
        count['weight_graphs']+=1
        for s in range(1<<n):
            w=corr(n,s); assert rank_ok(n,w)
            assert all(bit(n,w,i,j)==(((s>>i)^(s>>j))&1) for i,j in itertools.product(range(n),repeat=2))
            c=cost(n,A,s); best=s
            for i in range(n):
                flip=s^(1<<i); d=cost(n,A,flip)-c
                signed=sum(A[min(i,j)][max(i,j)]*sign(n,w,i,j) for j in range(n) if i!=j)
                assert d==-signed
                if cost(n,A,flip)<=cost(n,A,best):best=flip
                count['flip_deltas']+=1
            strict=best if cost(n,A,best)<c else s
            assert strict==s or cost(n,A,strict)<c
            assert (strict==s)==check(n,A,w)
            if strict==s:count['fixed_points']+=1
            count['sign_assignments']+=1
for q,n,a in [(0,2,10),(2,0,1),(1,2,0),(4,3,7)]:
    assert not (q!=0 and n>0 and a.bit_length()==n*n*q.bit_length()+1)
    count['invalid_headers']+=1
print(json.dumps(count,sort_keys=True))
