"""Sparse Boolean polynomial pullback and constructive field kernel."""
from controls import subsets, minimum_nonzero
from math import comb
import random

def mul(a,b,p):
    r={}
    for x,v in a.items():
        for y,w in b.items():
            r[x|y]=(r.get(x|y,0)+v*w)%p
    return {x:v for x,v in r.items() if v}
def add_scaled(a,b,z,p):
    for x,v in b.items():
        a[x]=(a.get(x,0)+z*v)%p
        if not a[x]:del a[x]
def evaluate(f,x,p):
    return sum(v for u,v in f.items() if u&x==u)%p

def pullbacks(G,d,p):
    for mask in subsets(len(G),d):
        f={0:1}
        for i in range(len(G)):
            if mask>>i&1:f=mul(f,G[i],p)
        yield mask,f

def find_relation(G,d,p):
    """Actual pivot reduction, carry a certificate of row dependency."""
    basis={}
    count=0
    for o,v in pullbacks(G,d,p):
        count+=1; c={o:1}
        while v:
            i=min(v)
            if i not in basis:
                scale=pow(v[i],-1,p)
                basis[i]=({j:a*scale%p for j,a in v.items()},{j:a*scale%p for j,a in c.items()})
                break
            bv,bc=basis[i]; scale=-v[i]%p
            add_scaled(v,bv,scale,p);add_scaled(c,bc,scale,p)
        else:
            assert c
            return c,count,len(basis)
    return None,count,len(basis)

def verify(G,a,p):
    z={}
    for mask,v in a.items():
        f={0:1}
        for i in range(len(G)):
            if mask>>i&1:f=mul(f,G[i],p)
        add_scaled(z,f,v,p)
    assert not z
    U=minimum_nonzero(a,p)
    assert evaluate(a,U,p)!=0
    return U

def check():
    # Veronese map with only pair products: each coordinate is degree 2.
    # Output weights≤1 occur, but weight≤2 no longer all occur.
    n=10
    G=[{(1<<a)|(1<<b):1} for a in range(n) for b in range(a+1,n)]
    for p in (2,3,5):
        c,count,r=find_relation(G,2,p)
        assert c is not None; y=verify(G,c,p)
        assert find_relation(G,1,p)[0] is None
        for x in range(1<<n):
            out=sum(evaluate(f,x,p)<<i for i,f in enumerate(G))
            assert out!=y and evaluate(c,out,p)==0
        print(f"pair map n={n} m={len(G)} p={p}: first d2 dependency at {count} rows, rank={r}, avoiding weight={y.bit_count()}, d1 full rank")
    # Degree 128, 160, 320 but explicit support small: shared long monomial
    # times a pair monomial, then the same sparse dependency proof.
    r=random.Random(2527)
    for length in (128,160,320):
        high=((1<<length)-1)^((1<<n)-1)
        H=[{u|high:v for u,v in f.items()} for f in G]
        c,count,rank=find_relation(H,2,2); assert c
        y=verify(H,c,2)
        for x in [r.getrandbits(length) for _ in range(100)]+[high|x for x in range(1<<n)]:
            out=sum(evaluate(f,x,2)<<i for i,f in enumerate(H))
            assert out!=y and not evaluate(c,out,2)
        print(f"high degree={length-n+2}, outputs={len(H)}, pivot rank={rank}, avoiding weight={y.bit_count()}")
    # For prime-power moduli, lift nonzero field coefficient vectors by p^(s-1).
    # The input function must still be literally Boolean over the ring.
    for p in (2,3,5):
        a,_,_=find_relation(G,2,p)
        for s in (2,3,4):
            q=p**s; A={u:v*p**(s-1) for u,v in a.items()}
            assert verify(G,A,q)==minimum_nonzero(A,q)
    print("nine prime-power coefficient-kernel lifts checked")
if __name__=="__main__":check()
