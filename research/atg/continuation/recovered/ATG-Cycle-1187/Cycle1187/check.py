from itertools import product
from random import Random
r=Random(1187)
checks=0

def token_len(C):return 2+sum(i+3 for i,b in C)
def encode_tokens(C):
    return (0,)+sum(((2+b,)+(4,)*(i+1)+(5,) for i,b in C),())+(1,)
def block(C,M):
    return [C,C]+[[(M-i,0),(M-i,1)] for i,b in C]
def clause_token(C,p):
    assert 0<=p<token_len(C)
    if p==0:return 0
    p-=1
    for i,b in C:
        if p==0:return 2+b
        if p<=i+1:return 4
        if p==i+2:return 5
        p-=i+3
    assert p==0
    return 1
def block_token(C,M,p):
    for D in block(C,M):
        n=token_len(D)
        if p<n:return clause_token(D,p)
        p-=n
    raise IndexError
def raw_native(clauses,M):
    def enc3(x):return tuple((x>>j)&1 for j in (2,1,0))
    return sum((tuple(b for D in block(C,M) for t in encode_tokens(D) for b in enc3(t))
                for C in clauses),())+(1,)
def raw_bit_at(fetch,J,M,p):
    B=6*M+46
    if p==3*B*J:return 1
    assert 0<=p<3*B*J
    k,bit=divmod(p,3);j,local=divmod(k,B)
    return (block_token(fetch(j),M,local)>>(2-bit))&1
def val(C,w):return any(w[i]==bool(b) for i,b in C)
for _ in range(750):
    M=r.randrange(0,10);J=r.randrange(1,6)
    C=[[(r.randrange(M+1),r.randrange(2)) for _ in range(3)] for _ in range(J)]
    raw=raw_native(C,M)
    assert len(raw)==J*3*(6*M+46)+1;checks+=1
    assert all(raw_bit_at(lambda j:C[j],J,M,i)==b for i,b in enumerate(raw))
    checks+=len(raw)
    for w in product((False,True),repeat=M+1):
        assert all(val(D,w) for D in C)==all(val(D,w) for c in C for D in block(c,M))
        checks+=1
# Very large unary spans can be indexed without materializing even one block.
for k in (32,64,128,256):
    M=(1<<k)-1
    C=[(M,0),(M//2,1),(1,0)]
    off=0
    for D in block(C,M):
        L=token_len(D)
        assert block_token(C,M,off)==0
        assert block_token(C,M,off+L-1)==1
        offset=off+1
        for i,b in D:
            assert block_token(C,M,offset)==2+b
            assert block_token(C,M,offset+1)==4
            assert block_token(C,M,offset+i+1)==4
            assert block_token(C,M,offset+i+2)==5
            offset+=i+3
        off+=L
        checks+=2+4*len(D)
    assert off==6*M+46
# Exact trace sizes and capacity bound.
for _ in range(20000):
    q=r.randrange(1,1000);n=r.randrange(10000);t=r.randrange(1,100000)
    w=(q+1).bit_length()
    Z=(q+2)*w+(t+1)*(q+n+4+15*(t+1))+1
    assert Z>=15*(t+1)**2>10*(t+1)
    checks+=1
    d=r.randrange(10,10000)
    assert (d+1)*(t+1)+1>10*(t+1);checks+=1
# Exact recurrence envelope.
for _ in range(5000):
    A=r.randrange(1,20);b=r.randrange(1,4);B0=r.randrange(1,10);B=B0;e=0
    for k in range(4):
        assert B<=A**e*B0**(b**k);checks+=1
        B=r.randrange(1,A*B**b+1)
        e=1+b*e
print(f"{checks:,} finite trace, recurrence, raw-CNF random-access controls passed")
