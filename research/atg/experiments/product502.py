#!/usr/bin/env python3
"""R502 genuine product rectangle moment rank and dual contrast controls."""
from random import Random
from itertools import product
import rectangle496 as native
from rectangle496 import H,L,R,hist,cut,cnf,V,table
from lower486 import span,rank

def phi(v,m,d):return sum(1<<j for j,s in enumerate(s for s in range(1<<m) if s.bit_count()<=d) if v&s==s)
def flags(vals,m,b):
    # evaluation column spaces (vectors indexed by actual points)
    return [span(sum((1<<j) for j,v in enumerate(vals) if v&s==s) for s in range(1<<m) if s.bit_count()<=d) for d in range(b+1)]
def levels(vals,m,b):
    L={};old=[]
    for d in range(b+1):
        for j in range(len(vals)):
            if j not in L and phi(vals[j],m,d) not in span(phi(vals[k],m,d) for k in old):
                L[j]=d;old.append(j)
    return L

def orth(A,n):return [x for x in range(1<<n) if all((x&a).bit_count()%2==0 for a in A)]
def check(A,B,m,n,b,F):
    af=flags(A,m,b);bf=flags(B,n,b);a=[0]+[len(s).bit_length()-1 for s in af];d=[0]+[len(s).bit_length()-1 for s in bf]
    expected=sum((a[i+1]-a[i])*(d[j+1]-d[j]) for i in range(b+1) for j in range(b+1-i))
    rows=[phi(x|(y<<m),m+n,b) for x,y in product(A,B)]
    assert rank(rows)==expected
    al=levels(A,m,b);bl=levels(B,n,b);stair=[phi(A[i]|(B[j]<<m),m+n,b) for i,l in al.items() for j,k in bl.items() if l+k<=b]
    assert len(stair)==rank(stair)==expected
    # Candidate actual truth matrix, equivalently augmented row consistency.
    good=rank([v|(f<<(sum(1 for s in range(1<<(m+n)) if s.bit_count()<=b))) for v,f in zip(rows,F)])==expected
    found=False
    af=[{0}]+af;bf=[{0}]+bf
    for i in range(-1,b+1):
        for j in range(-1,b+1):
            if i+j<b-1:continue
            for x in orth(af[i+1],len(A)):
                for y in orth(bf[j+1],len(B)):
                    if sum(F[r*len(B)+s] for r in range(len(A)) for s in range(len(B)) if x>>r&1 and y>>s&1)%2:found=True
    assert found!=good
    return expected,good

def main():
    # Independently replay all cross words from four diagonal donor pairs.
    G={(i,j):hist(u+v,cut) for i,u in enumerate(L) for j,v in enumerate(R)}
    assert G==H
    # A second actual native machine emits one coordinate in each side visit.
    q=100
    def row(s,i,a,b):
        if i==0:return 0,a,b,2,1,1,0
        if i==3:return q,a,b,1,1,1,0
        emit=i if s in (5,cut+len(native.P2)+5) else 0
        return min(s+1,q-1),a,b,2,1,1,emit
    old=native.e;native.e=table(q,row)
    try:G={(i,j):hist(u+v,cut) for i,u in enumerate(L) for j,v in enumerate(R)}
    finally:native.e=old
    outputs={(i,j):''.join(rec[3] for _,rec in h[3]) for (i,j),h in G.items()}
    assert all(sum(len(rec[3]) for left,rec in h[3] if left)==1 for h in G.values())
    A=[int(outputs[i,0][0]) for i in range(4)];B=[int(outputs[0,j][1]) for j in range(4)]
    assert all(outputs[i,j]==str(A[i])+str(B[j]) for i,j in G)
    X=cnf([[1],[2]]);F=[int(V(X,outputs[i,j])) for i in range(4) for j in range(4)]
    r,good=check(A,B,1,1,1,F);assert r==3 and not good
    r2,good=check(A,B,1,1,2,F);assert r2==4 and good
    rng=Random(502);N=240;bad=0
    for _ in range(N):
        m=rng.randrange(1,4);n=rng.randrange(1,4);b=rng.randrange(0,4)
        A=[rng.randrange(1<<m) for _ in range(rng.randrange(1,6))];B=[rng.randrange(1<<n) for _ in range(rng.randrange(1,6))]
        if rng.random()<.6:
            coeff=rng.randrange(1<<sum(1 for s in range(1<<(m+n)) if s.bit_count()<=b));F=[(phi(x|(y<<m),m+n,b)&coeff).bit_count()%2 for x,y in product(A,B)]
        else:F=[rng.randrange(2) for _ in product(A,B)]
        _,good=check(A,B,m,n,b,F);bad+=not good
    print(f'R502: 32 real cross-word native histories (16 cut-product); direct product moment ranks 3 degree1 and 4 degree2; real conjunction degree1 obstruction; {N} exact rank/staircase/dual controls ({bad} nonrepresentable).')
if __name__=='__main__':main()
