#!/usr/bin/env python3
"""R438 actual native tag outputs and affine separation; no replacement D."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,run,cnf,parse,V
from barrier390 import tag_family

def bits(v,m):
    return ''.join(str((v>>j)&1) for j in range(m))

def vec(s):
    return sum((b=='1')<<j for j,b in enumerate(s))

def hull(points):
    if not points:return set()
    a=points[0];B={0}
    for p in points[1:]:B|={v^a^p for v in B}
    return {a^v for v in B}

def parity(v,h):return (v&h).bit_count()%2

def acquire(outputs,m):
    # Brute-force h here only as independent small-instance control;
    # paper algorithm computes an equation BASIS by Gaussian elimination.
    if not outputs:return [],set()
    P=[outputs[0]]
    while True:
        A=hull(P);a=P[0];v=None
        for h in range(1,1<<m):
            b=parity(a,h)
            if not all(parity(x,h)==b for x in A):continue
            bad=next((x for x in outputs if parity(x,h)!=b),None)
            if bad is not None:v=bad;break
        if v is None:return P,A
        assert v not in A
        P.append(v)
        assert len(hull(P))==2**(len(P)-1)

def unit(z):
    return cnf([[(i+1) if b=='1' else -(i+1)] for i,b in enumerate(z)])

def unit_source(m,N):
    # Actual native table scans through the fixed canonical wall and emits
    # the final sign-token bit's complement at each genuine ordered unit.
    positions=set();off=0
    for j in range(1,m+1):
        positions.add(off+6)
        off+=3*j+12
    q=N+2
    def rows(s,i,a,b):
        if i==3:return q,a,b,1,1,1,0
        emit=(2 if i==1 else 1) if s in positions and i in (1,2) else 0
        return min(s+1,q-1),a,b,2,1,1,emit
    return table(q,rows)

def first(e,X,k,N):
    for G in tag_family(X,k,N):
        ok,out,_=run(e,G)
        if ok and V(G,out):
            assert V(X,out)
            return vec(out)
    return None

def main():
    rng=Random(438)
    sets=points=ranksteps=0
    m=4;X0=unit('0000');N=len(X0)+90;k=3
    e=unit_source(m,N)
    forms=[unit(bits(z,m)) for z in range(1<<m)]
    outputs=[]
    for X in forms:
        v=first(e,X,k,N)
        assert v is not None and V(X,bits(v,m))
        outputs.append(v)
    P,A=acquire(outputs,m)
    assert A==set(range(1<<m)) and len(P)==m+1
    sets+=1;points+=len(P)
    for _ in range(60):
        S=rng.sample(outputs,rng.randrange(len(outputs)+1))
        P,A=acquire(S,m)
        assert A==hull(S)
        sets+=1;points+=len(P)
    for _ in range(120):
        # Actual serialized source emits an answer chosen from fixed
        # first raw bit history; random stationary-work rows also tested.
        q=rng.randrange(1,6)
        rr={(s,i,a,b):(rng.randrange(q+2),rng.randrange(3),rng.randrange(3),
                      rng.randrange(3),1,1,rng.randrange(3))
            for s in range(q) for i in range(4) for a in range(3) for b in range(3)}
        E=table(q,lambda s,i,a,b:rr[s,i,a,b])
        S=[]
        for X in forms[:10]:
            mm=parse(X)[1]
            for G in tag_family(X,k,N):
                ok,out,_=run(E,G)
                if ok and len(out)==mm:S.append(vec(out))
        P,C=acquire(S,m)
        assert C==hull(S)
        sets+=1;points+=len(P)
    P=[];observed=[]
    for _ in range(m+1):
        A=hull(P)
        X=next(X for X in forms if all(not V(X,bits(v,m)) for v in A))
        v=first(e,X,k,N)
        assert v not in A and V(X,bits(v,m))
        assert all(not V(X,bits(w,m)) for w in P)
        observed.append(X);P.append(v);ranksteps+=1
    for i,X in enumerate(observed):
        assert V(X,bits(P[i],m))
        assert all(not V(X,bits(P[j],m)) for j in range(i))
    # Common zero decoder: arbitrary supplied witnesses can drive rank,
    # actual first-verifying canonical source emits zero once for all.
    forms=[cnf([[-j],[m,-m]]) for j in range(1,m+1)]
    def zero(s,i,a,b):return s+1,a,b,1,1,1,1
    Z=table(m,zero)
    oldP=[];newP=[]
    for j,X in enumerate(forms):
        if not any(V(X,bits(v,m)) for v in hull(oldP)):
            v=((1<<m)-1)^(1<<j)
            assert V(X,bits(v,m)) and v not in hull(oldP)
            oldP.append(v)
        if not any(V(X,bits(v,m)) for v in hull(newP)):
            v=first(Z,X,2,len(X)+84);assert v==0
            newP.append(v)
    assert len(oldP)==m and len(newP)==1
    # Marker retained before common compressible tail; actual syntax.
    marker=cnf([[1,-1]])
    for k in range(1,10):
        d=(k-1).bit_length();X=unit('1010')
        N=len(X)+24+9*d+len(marker)+231+48
        words=[]
        for i in range(k):
            ib=format(i,f'0{d}b') if d else ''
            tag=cnf([[1,-1]+[1 if b=='1' else -1 for b in ib]])
            rem=N-len(X)-len(tag)-len(marker)
            b=next(b for b in range(8) if (rem-33*b)%24==0)
            R=(rem-33*b)//24
            G=X+tag+marker+cnf([[1,-1,1]]*b+[[1,-1]]*R)
            assert len(G)==N and V(G,'1010')
            words.append(G)
        assert len(set(words))==k
    print(f'R438: {sets} actual accepted-output hull checks ({points} extracted points), {ranksteps} verified original canonical rank steps, common-decoder and marker arithmetic passed.')
if __name__=='__main__':main()
