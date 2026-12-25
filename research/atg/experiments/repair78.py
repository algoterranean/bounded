"""Finite regression tests for edition 16. Run python3 -B experiments/repair78.py.

The report controls below are isolated in functions, with three additional
controls for arbitrary repair order, guarded deadlines and table padding.
These examples test finite instances only.
"""
from itertools import product
from functools import lru_cache


@lru_cache(None)
def repair(costs):
    """All possible choices of a cell with a bad prefix before a legal answer."""
    if sum(costs) == 0:
        return 0
    lengths = set()
    for i, n in enumerate(costs):
        if n:
            lengths.add(1 + repair(costs[:i]+(n-1,)+costs[i+1:]))
    assert lengths == {sum(costs)}
    return max(lengths)


def principal():
    n = 0
    for costs in product(range(6), repeat=4):
        assert repair(costs) <= 20
        n += 1
    print('stacks', n)
    n = 0
    for M,k,j in product(range(3,10),range(1,9),range(1,4)):
        width=M**((k+2)**j)
        assert (width+2)**k<=width**(k+2)==M**((k+2)**(j+1))
        n += 1
    print('window', n)
    n=0
    for a,l in product(range(1,11),range(3,41)):
        # Enlarge an l-input truth table by ignoring < a new coordinates.
        w=a*((l+a-1)//a)
        assert l<=w<l+a
        for x in range(8):
            for p in range(1<<(w-l)):
                assert ((x<<(w-l))|p)>>(w-l)==x
        n+=1
    print('extension',n)


def test_L78():
    from itertools import product
    def moves(a,b):
        i=j=0
        while (i,j)!=(a,b):
            if i!=a and (j==b or (i+j)%2==0): i+=1
            else: j+=1
        return i+j
    assert all(moves(a,b)==a+b<=14 for a,b in product(range(8), repeat=2))
    print('L78',64)


def test_X78():
    from itertools import product
    n=0
    for c,f in product(range(8),repeat=2):
        for good in range(4):
            a=all(not(good>>y&1) or c>>e&1 or z!=e%2 or f>>e&1
                  for e,y,z in product(range(3),range(2),range(2)))
            assert a==(not good or (c|f)==7)
            n+=1
    print("X78",n)


def test_Z78():
    checks=0
    for N in range(2,13):
        for k in range(1,5):
            r=k+2
            cap=N
            for j in range(4):
                assert cap==N**(r**j)
                assert N**(r**j+1)>cap
                assert (cap+2)**k<=cap**(r*r)
                cap=cap**r
                checks+=1
    print("Z78",checks)


def test_D79():
    from itertools import product
    count=0
    for a,b in product(product(range(8),repeat=2),repeat=2):
        assert len(set(range(8))-set(a+b))>=4
        count+=1
    print("D79",count)


def test_A79():
    from itertools import product
    from fractions import Fraction as F
    done=0
    for masks in product(range(1,16), repeat=3):
        allgood=F(1)
        for z in masks:allgood*=1-(1-F(z.bit_count(),4))**8
        assert allgood>F(2,3)
        done+=1
    print("A79",done)


def test_R79():
    from itertools import combinations_with_replacement
    from fractions import Fraction
    w=[0,0,0,50,72,83,89,93,96,100]
    a,b=993093,10**6
    assert 2*a**100>b**100
    count=0
    for l in range(1,8):
        for row in combinations_with_replacement(range(3,9),l):
            if sum(840//j for j in row)>=840:continue
            count+=1
            if row==(3,3):continue
            v=row[::-1]
            q=[sum(w[j] for j in v[:i+1])+sum(w[j]-w[j-1] for j in v[i+1:]) for i in range(l)]
            m=max(q)
            assert sum(a**t*b**(m-t) for t in q)<=b**m
    assert count==414
    norm=4*18**2+sum((w[j]-w[j-1])**2 for j in range(5,10))
    assert norm==1494 and Fraction(2*norm,30000)==Fraction(249,2500)
    print("R79",count,norm)


def test_E80():
    from itertools import combinations_with_replacement
    w=[0,0,0,463,694,807,870,912,954,1000]
    a,b=9993071,10**7
    assert 2*a**1000>b**1000
    nonempty=0
    for l in range(1,8):
        for v in combinations_with_replacement(range(3,9),l):
            if sum(840//j for j in v)>=840:continue
            nonempty+=1
            r=v[::-1]
            x=sum(w[j]-w[j-1] for j in r)
            q=[]
            for j in r:
                x+=w[j-1]
                q.append(x)
            d=r[0]
            if len(set(r))==1 and l>=2:
                assert (l-1)*(w[min(9,2*d-2)]-w[d])<=w[d]
                q[0]+=42
                if d==3:q[1]+=126
            # Use rounded-up interval lengths on a common grid.
            assert sum((10**8*a**t+b**t-1)//(b**t) for t in q)<=10**8
    C=[347]*4+[226,126,84,84,92]
    S=sum(x*x for x in C)
    assert 7*S<4000000 and nonempty==414
    print("E80",nonempty,S)


def test_E801():
    from itertools import product
    for a,b,c,d,e,f,g,h in product(range(2),repeat=8):
        v=(a^d)&(e^h)
        w=(c^d)&e
        x=a&(f^h)
        y=d&(g^e)
        z=(a^b)&h
        p=(c^a)&(e^f)
        q=(b^d)&(g^h)
        assert (v^y^z^q,x^z,w^y,v^w^x^p)==(a*e^b*g,a*f^b*h,c*e^d*g,c*f^d*h)
    print('E80c',256)


def test_G80():
    from itertools import product, combinations
    from math import comb
    cases=0
    for K in range(2,8):
        ties=sum(v.count(0)==max(v.count(j) for j in range(3)) for v in product(range(3),repeat=K))
        assert ties>3**(K-1)
        cases+=1
    n=0
    for v in product(range(4),repeat=6):
        for bit in (0,1):
            hits=[i for i,x in enumerate(v) if x>>1==bit]
            if len(hits)<4:continue
            for rank,subset in enumerate(combinations(hits,2)):
                reconstructed=tuple((2*bit+(x&1)) if i in subset else x for i,x in enumerate(v))
                assert reconstructed==v
                choices=list(combinations([i for i,x in enumerate(reconstructed) if x>>1==bit],2))
                assert choices.index(subset)==rank
                n+=1
    for b,H in product(range(3,6),range(1,7)):
        t=16*b*b*(H+4)
        l=t//(4*b)
        s=t//2+t//b
        a=comb(s,l).bit_length()-1
        c=(comb(t,l)-1).bit_length()
        assert l+a-c-H>=3
    print("G80",cases,n)


def test_X81():
    from fractions import Fraction
    n=0
    for t in range(1,4):
        for b in range(1,5):
            choices=1<<(t-1)
            assert choices*(1<<(b-1))**t==(1<<(b*t-1))
            if b>=t:
                assert choices*(1<<(b-t))==(1<<(b-1))
            n+=1
    for m in range(100):
        assert Fraction(2**m,3**(2*m+4))<=Fraction(1,2**(m+2))
        n+=1
    print("X81",n)


def test_Z81():
    from collections import defaultdict
    p=defaultdict(list)
    for i in (1,2):
        for m in range(14):
            for k in range(1,8):
                M=m+k.bit_length()+2
                B=M**((k+2)**i)
                S=B**((k+2)**2)
                assert B**9<=S and (B+2)**k<=B**(k+2)
                p[S].append((i,m,k,B))
                if 2**m<=B: assert m<S.bit_length() and 2**m<=S
    assert all(sum(B for i,m,k,B in a if i==j)**9 <= 16**9*s for j in (1,2) for s,a in p.items())
    print("Z81",sum(map(len,p.values())))


def test_R82():
    from itertools import combinations_with_replacement
    W=(0,0,0,463,694,807,870,912,954,1000)
    num=0
    for l in range(1,8):
        for a in combinations_with_replacement(range(3,9),l):
            if sum(840//d for d in a)>=840:continue
            num+=1
            row=a[::-1]
            active=l>=2 and len(set(row))==1
            if active:
                d=row[0]
                assert (l-1)*(W[min(9,2*d-2)]-W[d])<=W[d]
            terms=[]
            for i in range(l):
                t=sum(W[d] for d in row[:i+1])+sum(W[d]-W[d-1] for d in row[i+1:])
                if active and i==0:t+=42
                if active and i==1 and row[0]==3:t+=126
                # ceil(10^6 * 2^(-t/1000)) by integer bisection
                lo,hi=0,10**6
                while hi-lo>1:
                    mid=(lo+hi)//2
                    if mid**1000<<t >= 10**6000:hi=mid
                    else:lo=mid
                terms.append(hi)
            assert sum(terms)<=10**6
    assert num==414
    deltas=[W[d]-W[d-1] for d in range(3,9)]
    assert min(deltas)==42
    assert min(W[d]-W[d-2] for d in range(3,9))>=84
    for gap in range(11,10000):
        a=gap-10
        assert a>=1 and 1+2*(1+1+1)+(1+a+1)+1==gap
    print("R82",num,9989)


def test_G82():
    from itertools import product
    def syndrome(v):
        return (v^(31 if v&16 else 0))&15
    masks=[v for v in range(32) if v.bit_count()<=2]
    n=f=0
    for rows in product(masks,repeat=2):
        for v in range(32):
            i=next((k for k,x in enumerate(rows) if syndrome(v)==syndrome(x)),None)
            if i is not None and rows[i]!=v:
                f+=1
                i=None
            assert i==next((k for k,x in enumerate(rows) if v==x),None)
            n+=1
    print("G82",n,f)


def test_D83():
    from math import comb
    count=0
    for H in range(1,8):
     for b in range(3,10):
      t=16*b*b*(H+4)
      l=t//(4*b)
      for d in range(1,12):
       s=(t+(1<<d)-1)//(1<<d)+t//b
       a=comb(s,l).bit_length()-1
       v=(comb(t,l)-1).bit_length()
       assert d*l+a-v-H>=3
       count+=1
    print("D83",count)


def test_L83():
    from collections import defaultdict
    from fractions import Fraction as Q
    H=defaultdict(list)
    for i in (1,2):
     for m in range(15):
      for k in range(1,15):
       M=m+k.bit_length()+2
       B=M**((k+2)**i)
       S=B**((k+2)**2)
       H[i,S].append((m,k))
       assert B**9<=S and (B+2)**k <= B**(k+2)
    assert all(len(X)==len({k for m,k in X}) for X in H.values())
    for d in range(1,14):
     for D in range(d+1,20):
      a=Q(D-d,d*(D+1))
      assert (1+a)*(1+Q(1,D))==1+Q(1,d)
    for t in range(11,10001):
     assert 2+3+3+2+(t-10)==t
    print('L83',sum(map(len,H.values())),9990)


def test_A84():
    from fractions import Fraction as F
    checks=0
    for cells in range(1,13):
     for B in range(1,9):
      p=F(B-1,B)**(B*(3*cells+3))
      assert cells*p<F(1,3)
      assert (1-p)**cells>F(2,3)
      checks+=1
    print('A84',checks)


if __name__ == "__main__":
    principal()
    test_L78()
    test_X78()
    test_Z78()
    test_D79()
    test_A79()
    test_R79()
    test_E80()
    test_E801()
    test_G80()
    test_X81()
    test_Z81()
    test_R82()
    test_G82()
    test_D83()
    test_L83()
    test_A84()
