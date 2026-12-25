#!/usr/bin/env python3
"""R526 actual arbitrary-prefix forced histories and erasure rigidity."""
from itertools import product
from random import Random
from math import comb
from forced520 import pad,cnf,V,table,read_table,L,R,N

def phi(v,h,b):return sum(1<<j for j,s in enumerate(s for s in range(1<<h) if s.bit_count()<=b) if v&s==s)
def rank(xs):
    piv={}
    for x in xs:
        while x:
            k=x.bit_length()-1
            if k not in piv:piv[k]=x;break
            x^=piv[k]
    return len(piv)
def bit(s):return sum((x=='1')<<i for i,x in enumerate(s))
def check(S,a,h,m,b):
    D=sum(comb(h,i) for i in range(b+1));sr=[phi(t,h,1) for t in S];v=[phi(a[t]|(t<<m),m+h,b) for t in S]
    assert rank(phi(t,h,b) for t in S)==D
    affine=all(rank(x|(((a[t]>>j)&1)<<(h+1)) for x,t in zip(sr,S))==h+1 for j in range(m))
    assert (rank(v)==D)==affine
    return rank(v)
def actual_cube(quadratic):
    F=cnf([[3,-3]]);m=3;h=4
    pos=[len(F)+6,len(F)+len(cnf([[4]]))+6,L+6,L+len(cnf([[5]]))+6];last=pos[-1]+1
    states=[]
    for p in range(last+1):
        j=sum(s<=p for s in pos);states.extend(('scan',p,a) for a in product((0,1),repeat=j))
    states.extend(('emit',a,j) for a in product((0,1),repeat=4) for j in range(m+h))
    ids={x:i for i,x in enumerate(states)};q=len(states)
    def output(x):
        t=(x[0],x[2],x[1],x[3]);a=(t[0]*t[1] if quadratic else t[0],t[1],t[2]);return a+t
    def row(s,i,a,b):
        st=states[s]
        if st[0]=='scan':
            _,p,x=st
            if i==0:return 0,a,b,2,1,1,0
            if i==3:
                if len(x)!=4:return q+1,a,b,1,1,1,0
                return ids[('emit',x,1)],a,b,1,1,1,1+output(x)[0]
            p=min(p+1,last)
            if p in pos:x=x+(2-i,)
            return ids[('scan',p,x)],a,b,2,1,1,0
        _,x,j=st
        return (q if j==m+h-1 else ids[('emit',x,j+1)]),a,b,1,1,1,1+output(x)[j]
    e=table(q,row);_,rs=read_table(e);A={};Z={}
    for T in product((0,1),repeat=h):
        left=F+cnf([[4 if T[0] else -4],[6 if T[2] else -6]])
        right=cnf([[5 if T[1] else -5],[7 if T[3] else -7]])
        G=left+pad(L-len(left))+right+pad(R-len(right))+pad(N-L-R)
        raw=[0]+[int(x)+1 for x in G]+[3];s=i=0;y=''
        for _ in range((len(G)+2)**2):
            d,a,b,di,dj,dk,x=rs[((s*4+raw[i])*3)*3];assert a==b==0
            i,s=min(len(G)+1,max(0,i+di-1)),d
            if x:y+=str(x-1)
            if s>=q:break
        assert s==q and V(G,y) and y[m:]==''.join(map(str,T))
        t=bit(y[m:]);A[t]=bit(y[:m]);Z[t]=y
    return A,Z,F

def main():
    a,z,F=actual_cube(False);S=list(range(15));D=check(S,a,4,3,2);assert D==11
    X=F+cnf([[1],[2],[3]]);features=[phi(bit(z[t]),7,2) for t in S];p=sum(comb(7,j) for j in range(3))
    assert rank(x|(int(V(X,z[t][:3]))<<p) for t,x in zip(S,features))==D+1
    a,z,F=actual_cube(True);d=check(S,a,4,3,2);assert d>=D+comb(2,1)
    rng=Random(526);Ntest=220;strict=0
    for _ in range(Ntest):
        h=rng.randrange(3,6);m=rng.randrange(1,4);b=rng.randrange(1,h);holes=rng.randrange(0,2**(h-b-1));S=sorted(set(range(1<<h))-set(rng.sample(range(1<<h),holes)))
        affine=rng.random()<.5;A={}
        if affine:
            masks=[rng.randrange(1<<(h+1)) for _ in range(m)]
            for t in S:A[t]=sum((((t|(1<<h))&v).bit_count()%2)<<j for j,v in enumerate(masks))
        else:
            for t in S:A[t]=rng.randrange(1<<m)
        rr=check(S,A,h,m,b);strict+=rr>sum(comb(h,i) for i in range(b+1))
    # Quantitative leading monomial bound with random low-degree prefix forms.
    for h in range(3,6):
        for b in range(2,h):
            for d0 in range(2,b+1):
                P=1<<(sum(1 for s in range(1<<h) if s.bit_count()<=d0 and s<(1<<d0)-1))
                # exact monomial on first d0 bits, plus arbitrary lower-degree terms
                for _ in range(5):
                    mon=(1<<d0)-1;S=list(range(1<<h-0));coeff=rng.randrange(1<<sum(comb(h,i) for i in range(d0)))
                    A={t:int(t&mon==mon)^((phi(t,h,d0-1)&coeff).bit_count()%2) for t in S}
                    rr=check(S,A,h,1,b);assert rr>=sum(comb(h,i) for i in range(b+1))+comb(h-d0,b-d0+1)
    print(f'R526: 32 real forced native histories, affine joint rank {D}, quadratic joint rank {d}, genuine original-name degree-two obstruction; {Ntest} erasure rigidity controls ({strict} strictly larger).')
if __name__=='__main__':main()
