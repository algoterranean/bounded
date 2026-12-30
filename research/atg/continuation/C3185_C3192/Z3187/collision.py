"""Actual symmetric binary 3³ rank profile collision outside etale stratum.
Theoretical rank is exact over all characteristic-two fields; finite
fixtures verify original CP coordinates and all rank-one slice lines."""
from itertools import product
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2];sys.path.insert(0,str(B/'C3169_C3176/Z3171'))
from interp import Field

def add(*x):return tuple(sum(z)%2 for z in zip(*x))
def e(i):return tuple(int(i==j)for j in range(3))
def cp(W):return tuple(sum(u[i]*v[j]*w[h]for u,v,w in W)%2 for i,j,h in product(range(3),repeat=3))
Aterms=[(e(0),)*3,(e(1),e(1),e(2)),(e(1),e(2),e(1)),(e(2),e(1),e(1))]
Bterms=[(e(i),)*3 for i in range(3)]+[((1,1,1),)*3]
A=cp(Aterms);B=cp(Bterms)
assert all(A[(i*3+j)*3+k]==A[(j*3+k)*3+i] and B[(i*3+j)*3+k]==B[(j*3+k)*3+i]for i,j,k in product(range(3),repeat=3))
assert A!=B

def rank(K,M):
    R=list(map(list,M));r=0
    for j in range(len(R[0])):
        p=next((i for i in range(r,len(R))if R[i][j]),None)
        if p is None:continue
        R[r],R[p]=R[p],R[r];z=K.inv(R[r][j]);R[r]=[K.mul(z,x)for x in R[r]]
        for i in range(r+1,len(R)):
            z=R[i][j];R[i]=[x^K.mul(z,y)for x,y in zip(R[i],R[r])]
        r+=1
        if r==len(R):break
    return r

def slice_m(K,T,a):return [[K.dot(a,T[(i*3+j)*3:(i*3+j+1)*3])for j in range(3)]for i in range(3)]
def normal_lines(K):
    for a in product(range(K.q),repeat=3):
        if any(a) and next(x for x in a if x)==1:yield a

def main():
    cnt=0
    for e0 in (1,2,3,4,5):
        K=Field(e0)
        for T in (A,B):
            assert rank(K,tuple(T[9*i:9*(i+1)]for i in range(3)))==3
        linesA=[];linesB=[]
        for a in normal_lines(K):
            if rank(K,slice_m(K,A,a))==1:linesA.append(a)
            if rank(K,slice_m(K,B,a))==1:linesB.append(a)
            cnt+=2
        assert len(linesA)==2 and not linesB
        print('degree',e0,'actual rank-one slice lines A',linesA,'B',linesB)
    print('literal rank4 collision binary coordinates A',''.join(map(str,A)),'B',''.join(map(str,B)),'exact projective slice rank controls',cnt)
if __name__=='__main__':main()
