"""Exact GF4 low-rank perturbation detector; actual binary slice masks, no oracle."""
from pathlib import Path
import sys
from itertools import combinations,product
from random import Random
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3169_C3176/ROOT3175'))
from identifiable import *
from kernelcode import orbit_code,kruskal_by_kernel
from extension import mm4, tr4, dot4, inv4 as minv, add4, sc4
def add(A,B):return tuple(add4(a,b)for a,b in zip(A,B))
def diag(d):return tuple(tuple(x if i==j else 0 for j in range(len(d)))for i,x in enumerate(d))
def rank(A):return rank4rows(A,len(A[0]))
def mat(U,v,V):return mm4(mm4(U,diag(v)),V)
def cols(U,S):return tuple(tuple(a[j]for j in S)for a in U)
def rows(U,S):return tuple(U[j]for j in S)
def slice_(W,n,a):
    return mat(tr4([w[:n]for w in W]),[dot4(w[2*n:],a)for w in W],[w[n:2*n]for w in W])
def actual_slice(T,n,a):
    return tuple(tuple(xor(T[(i*n+j)*n+h] for h in range(n)if a[h])for j in range(n))for i in range(n))
def common_basis(U,V,t0,n):
    # Greedy shared-independent extension first. When stuck, augment a
    # shortest exchange path in the two actual represented linear matroids.
    from collections import deque
    H={i for i,x in enumerate(t0)if x}
    def indep1(S):return not S or rank(cols(U,sorted(S)))==len(S)
    def indep2(S):return not S or rank(rows(V,sorted(S)))==len(S)
    I=set();paths=0
    while len(I)<n:
        direct=next((x for x in sorted(H-I)if indep1(I|{x})and indep2(I|{x})),None)
        if direct is not None:I.add(direct);continue
        O=H-I
        start=[x for x in sorted(O)if indep1(I|{x})]
        goal={x for x in O if indep2(I|{x})}
        parents={x:None for x in start};q=deque(start);end=None
        while q:
            x=q.popleft()
            if x in goal:end=x;break
            if x in I:N=[y for y in sorted(O)if indep1((I-{x})|{y})]
            else:N=[y for y in sorted(I)if indep2((I-{y})|{x})]
            for y in N:
                if y not in parents:parents[y]=x;q.append(y)
        assert end is not None
        path=set();x=end
        while x is not None:path.add(x);x=parents[x]
        J=I^path;assert len(J)==len(I)+1 and indep1(J) and indep2(J)
        I=J;paths+=1
    return tuple(sorted(I)),tuple(j for j in range(len(t0))if j not in I),paths

def check(T,W,n,a):
    k=len(W);c=k-n
    assert c>=1 and cp_array(W,(n,)*3)==tuple(T)and all(x<2 for x in T)
    W=tuple(normalize(w,(n,)*3)for w in W)
    assert sorted(W)==sorted(square(w)for w in W)
    ks=[kruskal_by_kernel(tr4([w[m*n:(m+1)*n]for w in W]),k,c)[0]for m in range(3)]
    assert sum(ks)>=2*k+2
    A=actual_slice(T,n,a);Ai=minv(A);assert Ai and A==slice_(W,n,a)
    U=mm4(Ai,tr4([w[:n]for w in W]));V=tuple(w[n:2*n]for w in W);Z=tuple(w[2*n:]for w in W);t0=[dot4(z,a)for z in Z]
    S,R,paths=common_basis(U,V,t0,n)
    P=mm4(cols(U,S),diag([t0[j]for j in S]));Pi=minv(P);assert Pi
    # ratio z/t has a nonzero alpha-coordinate linear form precisely for
    # projectively nonbinary third factors. One free bit suffices to balance.
    f=[tuple((mul(x,inv4(t0[j]))>>1)&1 for x in Z[j])for j in S]
    paircount=sum(square(w)!=w for w in W)//2
    paired=sum(square(W[j])!=W[j] for j in S)
    assert len([v for v in f if any(v)])==paired and paired>=2*paircount-c
    def twice_score(prefix):
        l=len(prefix)
        return sum(1 if any(v[l:])else 2*(sum(x*y for x,y in zip(v[:l],prefix))%2)for v in f)
    b=()
    for i in range(n):
        q0,q1=twice_score(b+(0,)),twice_score(b+(1,))
        assert q0+q1==2*twice_score(b)
        b+=(int(q1>q0),)
    z=[dot4(w,b)for w in Z]
    B0=actual_slice(T,n,b);assert B0==slice_(W,n,b)
    B=mm4(mm4(Pi,mm4(Ai,B0)),P)
    d=diag([mul(z[j],inv4(t0[j]))for j in S])
    E=mm4(add(mm4(mm4(Pi,cols(U,R)),diag([z[j]for j in R])),
               mm4(d,mm4(mm4(Pi,cols(U,R)),diag([t0[j]for j in R])))),mm4(rows(V,R),P))
    assert B==add(d,E) and rank(E)<=c
    F=add(mm4(B,B),B);F0=add(mm4(d,d),d)
    assert add(F,F0)==add(mm4(d,E),mm4(E,add(add(d,E),diag([1]*n))))
    assert rank(add(F,F0))<=2*c
    assert 2*rank(F0)==twice_score(b)>=paired
    assert rank(F)>=rank(F0)-2*c
    actualB=mm4(Ai,B0)
    assert rank(F)==rank(add(mm4(actualB,actualB),actualB))
    assert all(x<2 for row in actualB for x in row)
    if 2*paircount>9*c:assert rank(F)>2*c
    return paircount,paired,rank(F0),rank(F),tuple(b),ks
def main():
    rng=Random(3183);ct=0
    U=((1,1,0),(0,0,1));V=((1,0),(0,1),(1,0))
    S,R,paths=common_basis(U,V,(1,1,1),2)
    assert S==(1,2) and paths==1
    print('actual shortest exchange path forced on two linear matroids',S,paths,flush=True)
    for n,t in [(12,4),(20,5),(24,5),(24,6),(28,7),(32,8)]:
        T,W,_,_=family(n,t)
        a=tuple(int(i<2*t and i%2==0 or i>=2*t)for i in range(n))
        r=check(T,W,n,a);ct+=1
        print('defect1',n,t,'paired selected,diag rank,detector rank',r[1:4],'Kruskal',r[-1],flush=True)
        # nontrivial independently permuted/rescaled CP factors with same tensor
        V=[]
        for w in W:
            u,v=rng.randrange(1,4),rng.randrange(1,4)
            V.append(tuple(mul(x,u)for x in w[:n])+tuple(mul(x,v)for x in w[n:2*n])+tuple(mul(x,inv4(mul(u,v)))for x in w[2*n:]))
        rng.shuffle(V);r=check(T,V,n,a);ct+=1
        print('reordered scaled',n,'actual detector rank',r[3],flush=True)
    # c=2 orbit code: below universal pair threshold; find actual invertible A
    W,_=orbit_code(2);n=len(W[0])//3;T=cp_array(W,(n,)*3)
    found=None
    for _ in range(1000):
        a=tuple(rng.randrange(2)for _ in range(n))
        if minv(actual_slice(T,n,a)):found=a;break
    if found:
        r=check(T,W,n,found);ct+=1;print('orbitcode2',n,'paired,sel,diag,detector',r[:4],flush=True)
    else:print('orbitcode2 sampled no invertible slice; no conclusion',flush=True)
    print('actual full tensor controls',ct)
if __name__=='__main__':main()
