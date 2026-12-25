#!/usr/bin/env python3
"""R510 exact erasure and genuine prospective-hole replay controls."""
from itertools import product
from random import Random
import rectangle496 as native
from rectangle496 import L,R,cut,cnf,V,table,hist
from lower486 import span,rank
from product502 import phi,flags,orth

def bits(x,mask):return sum(1<<j for j,k in enumerate(mask) if x>>k&1)
def code(A,B,m,n,b):
    values=[x|(y<<m) for x,y in product(A,B)]
    mons=[s for s in range(1<<(m+n)) if s.bit_count()<=b]
    E=span(sum(1<<j for j,v in enumerate(values) if v&s==s) for s in mons)
    return values,E

def distance(C):return min(x.bit_count() for x in C if x)
def check(A,B,m,n,b,Z,f):
    vv,C=code(A,B,m,n,b);N=len(vv);O=[k for k in range(N) if k not in Z];Z=sorted(Z)
    D=orth(C,N);actual=rank(phi(vv[j],m+n,b) for j in O)
    assert actual==len(C).bit_length()-1-len(Z)+rank(bits(w,Z) for w in D)
    Cobs={bits(c,O) for c in C};assert (f in Cobs)==all((bits(w,O)&f).bit_count()%2==0 for w in D if bits(w,Z)==0)
    aa=flags(A,m,b);bb=flags(B,n,b)
    delta=min(distance(aa[i])*distance(bb[b-i]) for i in range(b+1));assert delta==distance(C)
    if len(Z)<delta:assert actual==len(C).bit_length()-1
    extensions=[c for c in C if bits(c,O)==f]
    if extensions:
        basis=[phi(vv[j],m+n,b) for j in O];Bspan=span(basis)
        for j in Z:
            labels={c>>j&1 for c in extensions}
            assert (len(labels)==1)==(phi(vv[j],m+n,b) in Bspan)
    return actual,delta

def main():
    rng=Random(510);N=240;stable=0
    for _ in range(N):
        m=rng.randrange(1,3);n=rng.randrange(1,3);b=rng.randrange(0,4)
        A=[rng.randrange(1<<m) for _ in range(rng.randrange(1,4))];B=[rng.randrange(1<<n) for _ in range(rng.randrange(1,4))]
        Z={j for j in range(len(A)*len(B)) if rng.random()<.35};f=rng.randrange(1<<(len(A)*len(B)-len(Z)))
        _,δ=check(A,B,m,n,b,Z,f);stable+=len(Z)<δ
    # A real native source with one actual append in each side visit, as R502.
    q=100
    def row(s,i,a,b):
        if i==0:return 0,a,b,2,1,1,0
        if i==3:return q,a,b,1,1,1,0
        return min(s+1,q-1),a,b,2,1,1,i if s in (5,cut+len(native.P2)+5) else 0
    old=native.e;native.e=table(q,row)
    try:
        # Observe all three bit combinations except 11, and only later replay
        # one candidate hole. Actual raw cells all tautologies, but positivity checked.
        O=[(i,j) for i in range(4) for j in range(4) if not (i>=2 and j>=2)]
        observed={(i,j):hist(L[i]+R[j],cut) for i,j in O}
        out=lambda h: ''.join(rec[3] for _,rec in h[3])
        A=[int(out(observed[i,0])[0]) for i in range(4)];B=[int(out(observed[0,j])[1]) for j in range(4)]
        assert sorted(A)==sorted(B)==[0,0,1,1]
        assert all(out(h)==str(A[i])+str(B[j]) for (i,j),h in observed.items())
        # Infer actually missing combination from observed products, not original replay.
        holes=[(i,j) for i in range(4) for j in range(4) if (i,j) not in observed];assert all(A[i]==B[j]==1 for i,j in holes)
        X=cnf([[1],[2]]);f=[int(V(X,out(observed[i,j]))) for i,j in observed];assert not any(f)
        rr=rank(phi(A[i]|(B[j]<<1),2,1) for i,j in observed);assert rr==3
        i,j=holes[0];pred=str(A[i])+str(B[j]);G=native.target(L[i]+R[j]);assert V(G,pred) and V(X,pred)
        assert phi(A[i]|(B[j]<<1),2,1) in span(phi(A[a]|(B[d]<<1),2,1) for a,d in observed)
        h=hist(L[i]+R[j],cut);actual_output=out(h);assert actual_output==pred and V(X,actual_output)
        # Three observed moments plus actual new 11 witness give odd truth parity.
        F=[(0,0),(1,0),(0,1),(1,1)];assert phi(0,2,1)^phi(1,2,1)^phi(2,2,1)^phi(3,2,1)==0
        assert sum(int(V(X,str(a)+str(b))) for a,b in F)%2==1
    finally:native.e=old
    print(f'R510: {N} exact erasure/shortening/distance corpora ({stable} distance-stable); 12 genuine observed native cells rank3, 4 unknown holes, one prioritized positive real replay gives genuine degree-one obstruction.')
if __name__=='__main__':main()
