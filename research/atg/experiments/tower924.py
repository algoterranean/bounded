#!/usr/bin/env python3
"""Actual native ScanDFA tower controls and unary prime refuter fixtures."""
from pathlib import Path
import sys,random,math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run
def tower(x):
    if '0' in x:return False
    n=len(x)
    while n>2:
        if n&(n-1):return False
        n=n.bit_length()-1
    return n==2
A=[2,4,16,65536]
checks=0
for J in range(3):
    a=A[J];q=a+2;sink=a+1
    def tr(s,i,x,y):
        if i==0:return(s,x,y,2,1,1,0)
        if i==1:return(sink,x,y,2,1,1,0)
        if i==2:return(min(s+1,sink),x,y,2,1,1,0)
        return(q if s in A[:J+1] else q+1,x,y,1,1,1,0)
    e=table(q,tr);assert read_table(e)
    ns={0,1,a-1,a,a+1,A[J+1]-1}
    ns.update(A[:J+1])
    for n in ns:
        for x in ('1'*n, '1'*(n-1)+'0' if n else ''):
            ok,out,t=run(e,x)
            assert not out and t==n+2 and ok==tower(x)
            checks+=1
    x='1'*A[J+1];assert tower(x) and not run(e,x)[0]
rng=random.Random(924);pchecks=0
def prime(n):return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
for q in range(1,30):
    for _ in range(8):
        nxt=[rng.randrange(q) for _ in range(q)];yes=[rng.randrange(2) for _ in range(q)]
        visited={};s=0;n=0
        while s not in visited:
            visited[s]=n;s=nxt[s];n+=1
        mu=visited[s];p=n-mu
        r=next(n for n in range(q+1,2*q+3) if prime(n));z=r*(1+p)
        def verdict(n):
            s=0
            for _ in range(n):s=nxt[s]
            return yes[s]
        assert r>=mu and z-r==r*p and verdict(r)==verdict(z)
        assert prime(r) and not prime(z)
        assert verdict(r)!=prime(r) or verdict(z)!=prime(z)
        pchecks+=1
print(f'tower924 PASS: {checks} exact n+2 actual native tower-window runs; 3 actual next-tower failures; {pchecks} polynomial unary-prime periodic refutations')
