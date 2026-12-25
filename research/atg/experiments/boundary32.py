"""PI-34 control fragment on serialized v1 rows, plus PI-40 path degrees.
The N+1 signal triggers three map transitions then rejection. A short sentinel
rejects immediately here, instead of dispatching to the separate SAT arm.
"""
import sys
from pathlib import Path
from math import isqrt
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import table, read_table, run

def timer(N):
    b=isqrt(N-1)+1
    loops,tail=divmod(N-b,b-1)
    # States 1..b write the ruler. Traversal and tail states follow.
    boundary=1+b+loops+tail
    first=boundary+1
    W=4
    maps=((1,0,3,2),(0,3,1,2),(0,3,2,1))
    q=first+4*W
    def rule(s,c,a,d):
        if s==0:
            return 1,0,0,2,2,1,0
        if s>=first:
            j,x=divmod(s-first,W)
            y=q+1 if j==3 else first+(j+1)*W+maps[j][x]
            return y,a,d,1,1,1,0
        if c==3:
            return q+1,a,d,1,1,1,0
        if s<=b:
            return s+1,2 if s in (1,b) else 1,d,2,0 if s==b else 2,1,0
        if s<=b+loops:
            direction=0 if (s-b-1)%2==0 else 2
            return s+(a==2),a,d,2,2-direction if a==2 else direction,1,0
        return s+1,a,d,1 if s==boundary else 2,1,1,0
    code=table(q,rule)
    width,rows=read_table(code)
    assert q==width
    for n in range(N+3):
        tape=[0]+[1+j%2 for j in range(n)]+[3]
        A=[0]*(b+3)
        s=i=u=0
        for t in range(1,(n+2)**2+1):
            s,A[u],d,di,du,dk,out=rows[36*s+9*tape[i]+3*A[u]]
            i=min(n+1,max(0,i+di-1))
            u=max(0,u+du-1)
            assert d==out==0 and dk==1
            if t==N+2 and n>N: assert s==first
            if t==N+5 and n>N: assert s==first+3*W+1
            if s>=q: break
        assert s==q+1 and t==(n+2 if n<=N else N+6)
    assert run(code,'0'*(N+1))==(False,'',N+6)
    return N+3

def paths():
    tested=0
    for f in product(range(3),repeat=3):
        reachable=0
        for j in range(6):
            sums=[0,0,0]
            for p in product(range(3),repeat=j):
                v=(0,)+p
                sums[v[-1]]+=all(f[v[i]]==v[i+1] for i in range(j))
            assert sums==[int(a==reachable) for a in range(3)]
            reachable=f[reachable]
            tested+=1
    return tested

print('boundary and path controls',sum(timer(N) for N in range(5,81)),paths())
