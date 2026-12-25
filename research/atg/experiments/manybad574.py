#!/usr/bin/env python3
"""R574 observed affine cover and profile degree controls."""
from itertools import product,combinations
from random import Random
from math import comb,ceil,log2
import piece568 as p
from forced520 import cnf,V,table,read_table,pad
from rigidity526 import phi,rank

def span(xs):
    S={0}
    for x in xs:S|={y^x for y in S}
    return frozenset(S)
def flats(d):
    spaces={frozenset({0})}
    for _ in range(d):spaces|={span(list(S)+[x]) for S in spaces for x in range(1<<d)}
    return {frozenset(x^a for x in S) for S in spaces for a in range(1<<d)}
def cover(G,Z,F):
    masks={frozenset(S&G) for S in F if S&G and not S&Z};D={frozenset():0}
    for S in masks:
        for A,c in list(D.items()):D[A|S]=min(D.get(A|S,999),c+1)
    return D[frozenset(G)]
def degree(G,Z,d):
    pts=sorted(G|Z)
    for q in range(d+1):
        rr=[phi(x,d,q) for x in pts];p0=sum(comb(d,j) for j in range(q+1))
        if rank(rr)==rank(v|(int(x in G)<<p0) for x,v in zip(pts,rr)):return q
    raise AssertionError

def actual():
    # Same genuine native layout as D568, with no AND auxiliary and with
    # residual delay iff Hamming weight≥2 of the three stored fresh bits.
    states=[z for z in p.states if z[0] not in ('tail','feat')]+[('tail',k,c) for k in range(3) for c in range(4)]
    ids={z:i for i,z in enumerate(states)};q=len(states)
    oldq,oldrs=p.q,p.rs
    def row(s,i,a,b):
        z=states[s]
        if z[0]=='tail':
            _,k,c=z;c=min(3,c+int(a==1))
            if k:return ids[('tail',k-1,c)],a,b,1,0,1,0
            return ids[('delay',)] if c>=2 else q,a,b,1,1,1,0
        if z[0]=='scan' and i==3:return ids[('tail',2,0)],a,b,1,0,1,0
        if z[0]=='scan' and z[1]+1==p.pos[-1] and i in (1,2):
            return ids[('scan',p.pos[-1],-1)],2-i,b,2,2,1,3-i
        d,aa,bb,di,dj,dk,x=p.row(p.ids[z],i,a,b)
        return (q if d==oldq else q+1 if d>oldq else ids[p.states[d]]),aa,bb,di,dj,dk,x
    p.q,p.rs=read_table(table(q,row));data={}
    try:
        for x in product((0,1),repeat=3):
            left=p.A+cnf([[(j+3)*(1 if x[j] else -1)] for j in range(3)]);right=p.B
            G=left+pad(p.L-len(left))+right+pad(p.R-len(right))+pad(p.N-p.L-p.R)
            assert V(G,'01'+''.join(map(str,x)))
            st,desc,out=p.native(G);assert out=='01'+''.join(map(str,x));data[x]=(st,desc,out)
    finally:p.q,p.rs=oldq,oldrs
    assert len({v[0][:-1] for v in data.values()})==1
    G={sum(x[j]<<j for j in range(3)) for x in data if sum(x)<=1};Z=set(range(8))-G
    assert len({v[1] for x,v in data.items() if sum(x)<=1})==len({v[1] for x,v in data.items() if sum(x)>1})==1
    assert next(v[1] for x,v in data.items() if sum(x)<=1)!=next(v[1] for x,v in data.items() if sum(x)>1)
    assert cover(G,Z,flats(3))==2 and degree(G,Z,3)==2
    # Actual output is affine in the checked tag-profile coordinates; a
    # genuine selected-clause probe conjunction on fresh names 3,4 escapes degree1.
    rows=[phi(int(v[2][::-1],2),5,1) for v in data.values()];label=[int(sum(x)<=1) for x in data];assert rank(rows+( []))==4
    assert rank(a|(g<<6) for a,g in zip(rows,label))==5
    X=cnf([[3],[4]]);f=[int(V(X,v[2][:4])) for v in data.values()];assert any(f)
    assert rank(a|(g<<6) for a,g in zip(rows,f))==5

def main():
    rng=Random(574);N=160;strong=0
    for _ in range(N):
        d=rng.randrange(1,5);F=flats(d);r=rng.randrange(d);ball={x for x in range(1<<d) if x.bit_count()<=r};G={x for x in ball if rng.random()<.8};Z={x for x in range(1<<d) if x not in ball and rng.random()<.8}
        if not G or not Z:continue
        f=(1<<d)-len(ball)-len(Z);k=max(k for k in range(d+1) if sum(comb(k,i) for i in range(r+1,k+1))<=f)
        B=cover(G,Z,F);s=min(d,len(Z).bit_length());q=degree(G,Z,d)
        assert B>=ceil(len(G)/(1<<k)) and B>=ceil(q/s)
        for S in F:
            if S&Z:continue
            # actual finite mathematical enlargement of safe affine piece.
            assert any(S<=T and not T&Z and len(T)>=2**(d-s) for T in F)
        strong+=ceil(len(G)/(1<<k))>1
    actual();print(f'R574: {N} finite many-bad ball/cover and degree-codim controls ({strong} nontrivial ball lower); 8 real common-key native successes, 4 good/4 bad need 2 pieces vs single-bad bound1, true profile degree2 and output degree1 verifier escape.')
if __name__=='__main__':main()
