#!/usr/bin/env python3
"""R430 tagged short menu and actual-witness rank controls, not a D simulator."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,run,cnf,V,parse

def tag(i,k):
    d=(k-1).bit_length()
    bits=format(i,f'0{d}b') if d else ''
    return cnf([[1,-1]+[1 if b=='1' else -1 for b in bits]])

P24=cnf([[1,-1]]);T33=cnf([[1,-1,1]])

def canon(X,i,k,N):
    prefix=X+tag(i,k)
    D=N-len(prefix)
    assert D>=231 and D%3==0
    b=next(b for b in range(8) if (D-33*b)%24==0)
    r=(D-33*b)//24
    return prefix+T33*b+P24*r,b

def aff(points):
    if not points:return set()
    a=points[0];span={0}
    for b in points[1:]:span |= {x^a^b for x in span}
    return {x^a for x in span}

def witness(v,m):
    return ''.join(str((v>>j)&1) for j in range(m))

def fallback(n,m,TD,UD,TC,UC,M):
    if n>UD:return 'long'
    if n>=TD:return 'direct'
    if TC<=n<=UC and m<=M:return 'compressed'
    return 'pool'

def main():
    rng=Random(430)
    checks=successes=ranksteps=rankruns=0
    # Actual native source emits x1=1 iff the input's one-bit count matches a
    # fixed residue, scanning through the genuine right wall.
    for p in range(2,8):
        for res in range(p):
            def rows(s,i,a,b):
                if i==3:return p,a,b,1,1,1,2 if s==res else 1
                return (s+int(i==2))%p,a,b,2,1,1,0
            e=table(p,rows)
            X=cnf([[1]]);k=3;N=len(X)+len(tag(0,k))+231+24*7
            canonwords=[]
            for i in range(k):
                G,b=canon(X,i,k,N)
                canonwords.append(G)
                assert len(G)==N and V(G,'1')
                ok,v,_=run(e,G)
                if ok and V(G,v):
                    # period p gives an actual short representative in r≤p.
                    assert any((lambda z:z[0] and V(X,z[1]))(run(e,X+tag(i,k)+T33*b+P24*r))
                               for r in range(p+1))
                    successes+=1
                checks+=1
            assert len(set(canonwords))==k
    for _ in range(400):
        m=5;d=3;points=[];seen=[]
        forms=[]
        for i in range(28):
            c=[[rng.choice((-1,1))*rng.randrange(1,m+1) for j in range(rng.randrange(1,4))]
               for _ in range(rng.randrange(1,5))]
            F=cnf(c);_,u=parse(F)
            W=[v for v in range(1<<u) if V(F,witness(v,u))]
            if W:forms.append((F,u,W))
        for _ in range(d+2):
            A=aff(points)
            missed=[(F,u,W) for F,u,W in forms if not any(V(F,witness(v,u)) for v in A)]
            if not missed:break
            F,u,W=rng.choice(missed);v=rng.choice(W) # actual zero-padded witness
            assert v not in A and F not in seen
            points.append(v);seen.append(F)
            assert len(aff(points))==2**(len(points)-1)
            assert all(any(V(G,witness(a,parse(G)[1])) for a in aff(points)) for G in seen)
            ranksteps+=1
        rankruns+=len(points)==d+2
    for _ in range(1000):
        TD=rng.randrange(10,100);UD=TD+rng.randrange(1,100)
        TC=rng.randrange(1,TD+1);UC=TD-1+rng.randrange(UD-TD+2);M=rng.randrange(1,100)
        n=rng.randrange(0,UD+20);m=rng.randrange(0,n+1)
        branch=fallback(n,m,TD,UD,TC,UC,M)
        if branch=='pool':
            assert n<TD
            assert n<TC or m>M
        if branch=='direct':assert TD<=n<=UD
        if branch=='compressed':assert TC<=n<=UC and m<=M
    print(f'R430: {checks} distinct canonical tagged cases ({successes} actual long successes have short menu members), {ranksteps} actual positive short-witness rank steps ({rankruns} rank exits), 1000 interval checks.')
if __name__=='__main__':main()
