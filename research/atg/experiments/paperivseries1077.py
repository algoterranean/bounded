"""Exact finite controls for the E1005 characteristic-two series kernels.
No assertion about nonstandard cuts is tested here.
"""
from itertools import product
from random import Random

def mul(a, b, size):
    return [sum(a[i] * b[n-i] for i in range(n+1)) % 2
            for n in range(size)]

def add(a, b):
    return [(x+y) % 2 for x,y in zip(a,b)]

def root_at(f, n):
    value=0
    while n:
        value ^= f[n]
        if n % 2: break
        n //= 2
    return value

def checks():
    rng=Random(1077)
    square_checks=root_checks=norm_checks=prefix_checks=0
    for length in range(1,11):
        for tail in product((0,1), repeat=length-1):
            f=(0,*tail)
            u=[root_at(f,n) for n in range(length)]
            sq=mul(u,u,length)
            assert add(sq,u)==list(f)
            assert sq==[u[n//2] if n%2==0 else 0 for n in range(length)]
            root_checks += length
            square_checks += length
    for trial in range(80):
        size=rng.randrange(10,151)
        z=[0]+[rng.randrange(2) for i in range(size-1)]
        z3=mul(mul(z,z,size),z,size)
        u=[root_at(z3,n) for n in range(size)]
        a=[rng.randrange(2) for i in range(size)]
        b=[rng.randrange(2) for i in range(size)]
        u1=add(u,[1]+[0]*(size-1))
        q=add(a,mul(b,u,size))
        v=add(a,mul(b,u1,size))
        norm=add(add(mul(a,a,size),mul(a,b,size)),
                 mul(mul(b,b,size),z3,size))
        assert mul(q,v,size)==norm
        for n in range(size):
            if norm[n]:
                assert any(q[:n+1])
            zp=z[:n+1]+[rng.randrange(2) for i in range(size-n-1)]
            fp=mul(mul(zp,zp,size),zp,size)
            assert root_at(fp,n)==u[n]
            prefix_checks += 1
        norm_checks+=size
    return square_checks, root_checks, norm_checks, prefix_checks

if __name__=="__main__":
    print("PASS square, root, norm, prefix finite coefficient checks:", checks())
