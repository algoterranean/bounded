"""Actual raw arbitrary-core graft, adaptive descriptor, finite selected prime."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def width(F):return max((v+1 for C in F for v,b in C),default=0)
def decode(raw):
    if len(raw)%3:raise ValueError('unaligned')
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    i=0;F=[]
    while i<len(ts):
        if ts[i]!=0:raise ValueError('clause')
        i+=1;C=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):raise ValueError('sign')
            b=ts[i]==2;i+=1;start=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==start or i>=len(ts) or ts[i]!=5:raise ValueError('name')
            C.append((i-start-1,b));i+=1
        if i>=len(ts):raise ValueError('close')
        i+=1;F.append(C)
    return F
def graft(B,C):
    f,g=decode(B),decode(C);a,b=width(f),width(g)
    assert a+b>0
    return N.encode_formula(f+[[(v+a,z) for v,z in cl] for cl in g]+[[(a+b-1,True),(a+b-1,False)]])
def bits(x,k):return [(x>>i)&1 for i in range(k)]
def digits(x,p,w):
    a=[]
    for _ in range(w):a.append(x%p);x//=p
    assert x==0
    return a
def vp(x,p):
    assert x>0;v=0
    while x%p==0:v+=1;x//=p
    return v
def descriptor(m,z):
    M=m+2
    a=2+(sum(z.trace)+z.t+z.q)%(M-1)
    b=1+(len(z.trace)+sum(z.clock)+int(z.yes))%M
    if b==a:b=1 if a!=1 else 2
    U=1+(sum((i+1)*v for i,v in enumerate(z.trace))+z.q)%M**2
    V=1+(len(z.clock)+sum(z.assignment)+z.n+int(z.yes))%M**2
    p=2+(z.q%2)
    return p,U,V,a,b
def modblock(m,D,positive):
    p,U,V,A,B=D;M=m+2;s=2*M.bit_length()+1;t=m+1
    assert 2**s>M**2 and A!=B
    X=abs(U*A**s-V*B**s);assert X
    c=min(vp(U,p)+s*vp(A,p),vp(V,p)+s*vp(B,p))
    q=t*(c+m);loss=max(1,t//2);w=q+loss;k=(p-1).bit_length()
    tag=[int(positive),int(p==3)]+[bit for v in (U,V,A,B) for bit in bits(v,(M*M).bit_length())]
    clauses=[[(i,bool(v))] for i,v in enumerate(tag)];nv=len(tag)
    def alloc(n):
        nonlocal nv
        a=list(range(nv,nv+n));nv+=n;return a
    xx=[alloc(k) for _ in range(w)];yy=[alloc(k) for _ in range(w)];cc=alloc(w+1)
    clauses.append([(cc[0],False)])
    for i in range(w):
        if i<q: clauses.extend([[(v,False)] for v in yy[i]])
        fields=xx[i]+yy[i]+[cc[i],cc[i+1]]
        for a,b,ci,co in product(range(2**k),range(2**k),range(2),range(2)):
            if not(a<p and b<p and a+b+ci==p*co):
                clauses.append([(v,not bool(z)) for v,z in zip(fields,bits(a,k)+bits(b,k)+[ci,co])])
    def assign(x,y):
        aa,bb=digits(x,p,w),digits(y,p,w);O=tag+[0]*(nv-len(tag));carry=0
        for i,(a,b) in enumerate(zip(aa,bb)):
            for v,z in zip(xx[i],bits(a,k)):O[v]=z
            for v,z in zip(yy[i],bits(b,k)):O[v]=z
            O[cc[i]]=carry;carry=(a+b+carry)//p
        O[cc[-1]]=carry
        return O
    x=0 if positive else pow(X,t,p**w);y=(-x)%p**w
    good=assign(0,0);test=assign(x,y);ok=y%p**q==0
    return N.encode_formula(clauses),good,test,ok
def code(q,sign):
    return N.serialize([N.Row(q if sign else q+1,(0,)*5+(1,)*6)]*(N.SCAN_D*q),q,5)
def packet(E,p,F,m,A,sign):
    q,table=p;mach=N.Machine(F,5,q,lambda s,a,v:table[N.scan_index(s,a,v)])
    rows=[Q.snap(mach)];mach.step();rows.append(Q.snap(mach))
    return Q.build(E,F,rows,m,A if sign else None)
cores=[[],[[]],[[(0,True)]],[[(1,False),(0,True)]],[[(0,False)],[(0,True)]],
       [[(2,False),(0,True)],[(1,True)],[(2,True),(1,False)]]]
rawcores=[N.encode_formula(F) for F in cores]
first=N.encode_formula([[(0,True)]])
val=qs=cross=projections=0;descs=set();maxraw=0
for m in range(1,4):
    rows=[]
    for q,sign in ((1,True),(2,False),(3,True)):
        E=code(q,sign);p=N.parse(E,5);z=packet(E,p,first,m,[1],sign)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z,p);qs+=1
        D=descriptor(m,z);descs.add(D);positive=q==1
        B,G,W,ok=modblock(m,D,positive);assert N.raw_verify(B,G)
        assert N.raw_verify(B,W)==ok;val+=2
        # Arbitrary core graft independent of any supplied assignments:
        # all actual core words checked, including unsat and empty.
        for i,C in enumerate(rawcores):
            F=graft(B,C);maxraw=max(maxraw,len(F))
            for a in product(range(2),repeat=width(cores[i])):
                a=list(a);coreok=N.raw_verify(C,a)
                assert N.raw_verify(F,G+a)==coreok;projections+=1
                assert N.raw_verify(F,W+a)==(ok and coreok);projections+=1
        # actual native second challenge binds arbitrary core projection
        idx=2 if sign else 4
        C=rawcores[idx];a=[1] if sign else [0];F=graft(B,C)
        z2=packet(E,p,F,m,G+a,sign)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(W+a),z2,p)==(sign or not(ok and N.raw_verify(C,a)));qs+=1
        # common core width: arbitrary differing clauses, same descriptor
        F2=graft(B,rawcores[4]);assert not N.raw_verify(F2,G+[1]);val+=1
        rows.append((D,positive,F,W+a,ok and N.raw_verify(C,a)))
    for i,j in product(range(3),repeat=2):
        di,pi,F,_,_=rows[i];dj,pj,_,Wj,okj=rows[j]
        if (di,pi)!=(dj,pj):
            assert not N.raw_verify(F,Wj);cross+=1
print('actual graft core projections',projections,'native Q',qs,'raw block/core controls',val,
      'cross-descriptor rejects',cross,'adaptive descriptors',len(descs),'max wrapped raw bits',maxraw)
