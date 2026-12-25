"""Finite exact heterogeneous dyadic difference elimination checks."""
import itertools as it, random
def solve(M,R,E):
    # anchor 0 fixed; all input natural lower bounds automatically included.
    n=len(M);V=set(range(n));edges={}
    def add(i,j,c):
        edges[i,j]=max(c,edges.get((i,j),c))
    for v in range(1,n):add(0,v,0)
    for i,j,c in E:add(i,j,c)
    save=[]
    for v in sorted(range(1,n),key=lambda v:M[v]):
        if any(i==j and c>0 for (i,j),c in edges.items()):return None
        incoming=[];outgoing=[]
        for (i,j),c in list(edges.items()):
            if j==v and i!=v:
                delta=(R[v]-R[i]-c)%M[v]
                incoming.append((i,c+delta))
            if i==v and j!=v:outgoing.append((j,c))
        assert incoming
        save.append((v,incoming))
        edges={e:c for e,c in edges.items() if v not in e}
        for i,c in incoming:
            for j,d in outgoing:add(i,j,c+d)
        V.remove(v)
    if any(i==j and c>0 for (i,j),c in edges.items()):return None
    x={0:0}
    for v,I in reversed(save):
        x[v]=max(x[i]+c for i,c in I)
    assert all(x[v]>=0 and x[v]%M[v]==R[v] for v in range(1,n))
    assert all(x[j]-x[i]>=c for i,j,c in E)
    return x
def brute(M,R,E,N):
    D=[[0]]+[list(range(r,N+1,m)) for m,r in zip(M[1:],R[1:])]
    return next((x for x in it.product(*D) if all(x[j]-x[i]>=c for i,j,c in E)),None)
def main():
    rng=random.Random(580);sat=0; checked=0
    for _ in range(2400):
        n=rng.randrange(2,6);N=rng.randrange(2,10)
        M=[1]+[1<<rng.randrange(4) for v in range(n-1)]
        R=[0]+[rng.randrange(m) for m in M[1:]]
        E=[(v,0,-N) for v in range(1,n)]
        for __ in range(rng.randrange(1,9)):
            i,j=rng.randrange(n),rng.randrange(n)
            E.append((i,j,rng.randrange(-7,5)))
        a=solve(M,R,E);b=brute(M,R,E,N)
        assert (a is None)==(b is None),(M,R,E,a,b)
        sat+=a is not None;checked+=len(E)
    # Different residues on equal variables, and feasible plain-difference cycle
    # but impossible committed mod-four gap.
    assert solve([1,2,4],[0,0,1],[(1,2,0),(2,1,0)]) is None
    E=[(0,1,0),(3,0,-4),(1,3,0),(1,2,1),(2,3,1),(3,1,-2)]
    assert solve([1,4,4,4],[0,0,1,0],E) is None
    assert solve([1,4,4,4],[0,0,1,2],E) is not None
    # Unbounded above, heterogeneous lengths with huge moduli, no modulus enumeration.
    M=[1,2**14,2**45,2**60];R=[0,5,129,17]
    assert solve(M,R,[(1,2,100),(3,2,1),(0,3,2**65)]) is not None
    print('L580 dyadic elimination controls 2400 bounded numeric fragments',sat,'SAT',checked,'actual difference edges; heterogeneous large modulus and residue cycle controls passed')
if __name__=='__main__':main()
