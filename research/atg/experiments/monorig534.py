#!/usr/bin/env python3
"""R534 actual monomial-forced original witness rigidity controls."""
from itertools import combinations,product
from random import Random
from math import comb
from rigidity526 import phi,rank,bit
from forced520 import pad,cnf,V,table,read_table

def gate_values(t,h,d):return sum((t&s==s)<<j for j,s in enumerate(s for s in range(1,1<<h) if s.bit_count()<=d))
def check(S,A,h,m,b,d):
    D=b*d;g=sum(comb(h,j) for j in range(1,d+1));N=sum(comb(h,j) for j in range(D+1))
    # enumerate only small degree subsets in high-dimensional encoded graph
    tuples=[s for j in range(b+1) for s in combinations(range(m+g),j)]
    def feat(v):return sum(all(v>>i&1 for i in s)<<k for k,s in enumerate(tuples))
    z=[A[t]|(gate_values(t,h,d)<<m) for t in S];R=[feat(v) for v in z];r=rank(R);assert rank(phi(t,h,D) for t in S)==N
    raw=[phi(t,h,d) for t in S];p=sum(comb(h,i) for i in range(d+1))
    low=all(rank(v|(((A[t]>>j)&1)<<p) for t,v in zip(S,raw))==p for j in range(m))
    assert (r==N)==low
    if low:
        p2=len(tuples)
        bad=0
        for a in set(A[t] for t in S):
            truth=[int(A[t]==a) for t in S]
            fit=rank(phi(t,h,D)|(f<<N) for t,f in zip(S,truth))==N
            assert fit==(rank(v|(f<<p2) for v,f in zip(R,truth))==r)
            if sum(truth)+(1<<h)-len(S)<2**(h-D):assert not fit
            bad+=not fit
        return r,bad
    return r,0

def actual_cube(high):
    h=6;m=3;d=2;F=cnf([[3,-3]])
    mons=[s for s in range(1,1<<h) if s.bit_count()<=d]
    name={s:m+i+1 for i,s in enumerate(mons)}
    # Ordinary AND equivalence, with singleton signs as actual fresh units.
    gate=[]
    for s in mons:
        if s.bit_count()==2:
            p,q=[name[1<<j] for j in range(h) if s>>j&1];g=name[s]
            gate.extend([[-g,p],[-g,q],[g,-p,-q]])
    gate=cnf(gate);L=480;R=((len(gate)+900+2)//3)*3;N=L+R+300
    leftorder=[0,2,4];rightorder=[1,3,5];pos=[];p=len(F)
    for j in leftorder:pos.append(p+6);p+=len(cnf([[name[1<<j]]]))
    p=L
    for j in rightorder:pos.append(p+6);p+=len(cnf([[name[1<<j]]]))
    last=pos[-1]+1;states=[]
    for p in range(last+1):states.extend(('scan',p,x) for x in product((0,1),repeat=sum(v<=p for v in pos)))
    states.extend(('emit',x,j) for x in product((0,1),repeat=h) for j in range(m+len(mons)))
    ids={x:i for i,x in enumerate(states)};q=len(states)
    def output(x):
        t=sum(x[i]<<j for i,j in enumerate(leftorder+rightorder));a=[int(t&3==3),int(t&12==12),int(t&48==48)]
        if high:a[0]=int(t&7==7)
        return tuple(a)+tuple(int(t&s==s) for s in mons)
    def row(s,i,a,b):
        st=states[s]
        if st[0]=='scan':
            _,p,x=st
            if i==0:return 0,a,b,2,1,1,0
            if i==3:
                if len(x)!=h:return q+1,a,b,1,1,1,0
                return ids[('emit',x,1)],a,b,1,1,1,1+output(x)[0]
            p=min(p+1,last)
            if p in pos:x=x+(2-i,)
            return ids[('scan',p,x)],a,b,2,1,1,0
        _,x,j=st
        return (q if j==m+len(mons)-1 else ids[('emit',x,j+1)]),a,b,1,1,1,1+output(x)[j]
    e=table(q,row);_,rs=read_table(e);A={}
    for t in range(1<<h):
        left=F+cnf([[name[1<<j] if t>>j&1 else -name[1<<j]] for j in leftorder]);right=cnf([[name[1<<j] if t>>j&1 else -name[1<<j]] for j in rightorder])+gate
        G=left+pad(L-len(left))+right+pad(R-len(right))+pad(N-L-R);assert len(G)==N
        witness='0'*m+''.join(str(int(t&s==s)) for s in mons);assert V(G,witness)
        raw=[0]+[int(v)+1 for v in G]+[3];s=i=0;y=''
        for _ in range((len(G)+2)**2):
            a0,a,b,di,dj,dk,x=rs[((s*4+raw[i])*3)*3];assert a==b==0
            i,s=min(len(G)+1,max(0,i+di-1)),a0
            if x:y+=str(x-1)
            if s>=q:break
        assert s==q and V(G,y) and y[m:]==witness[m:]
        A[t]=bit(y[:m])
    return A

def main():
    A=actual_cube(False);r,bad=check(list(range(64)),A,6,3,2,2);assert r==57 and bad>0
    A=actual_cube(True);r2,_=check(list(range(63)),A,6,3,2,2);assert r2>=r+comb(6-3,4-3+1)
    rng=Random(534);N=120;strict=0
    for _ in range(N):
        h=rng.randrange(3,6);d=2 if h==5 else 1;b=2 if h>=4 else 1;D=b*d;m=2
        holes=rng.randrange(2**(h-D-1));S=sorted(set(range(1<<h))-set(rng.sample(range(1<<h),holes)))
        if rng.random()<.5:
            p=sum(comb(h,i) for i in range(d+1));c=[rng.randrange(1<<p) for _ in range(m)]
            A={t:sum(((phi(t,h,d)&v).bit_count()%2)<<j for j,v in enumerate(c)) for t in S}
        else:A={t:rng.randrange(1<<m) for t in S}
        r0,b0=check(S,A,h,m,b,d);strict+=r0>sum(comb(h,i) for i in range(D+1))
    print(f'R534: 128 actual ordinary monomial-gate native histories, degree2 prefix rank {r}, degree3 prefix rank {r2}, {bad} true original-witness fiber degree obstructions; {N} erasure controls ({strict} strict).')
if __name__=='__main__':main()
