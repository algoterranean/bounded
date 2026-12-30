"""Exact binary rank lower/upper coincidence for even n, t pairs,
scalar part ≥4: block-rank detector with the actual cross-rank-one term."""
from identifiable import *
from centroid import slices,eye,inv,mm,add,rank
def combine(M,hs):
    n=len(M[0]);return tuple(xor(M[h][i]for h in hs)for i in range(n))
def select(n,t):
    d=n-2*t
    assert n%2==0 and t>=1 and d>=4
    A=list(range(0,2*t,2))+list(range(2*t,n))
    B=list(range(1,2*t,2))+list(range(2*t,2*t+(1 if t%2==0 else 2)))
    return A,B

def main():
    cnt=0
    for n in range(6,21,2):
        for t in range(1,(n-4)//2+1):
            T,W,_,full=family(n,t);M=slices(T,n)
            a,b=select(n,t);A=combine(M,a);B=combine(M,b);Ai=inv(A);assert Ai
            B=mm(Ai,B);F=add(mm(B,B),B)
            r=rank(F,n);assert r==2*t+2
            L=tuple((eye(n)[i]|(B[i]<<n))for i in range(n))+tuple(B[i]|(B[i]<<n)for i in range(n))
            assert rank(L,2*n)==n+2*t+2
            assert len(full)==n+t+1 and PW.cp(T,n,full,int.__and__)
            assert n+(r+1)//2==len(full);cnt+=1
            if t==max(range(1,(n-4)//2+1)):print('exact rank detector',n,t,'GF4 rank',n+1,'binary rank',n+t+1,'block rank',n+r)
    print('exact block rank lower/upper controls',cnt)
if __name__=='__main__':main()
