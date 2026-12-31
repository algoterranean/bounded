"""Dense binary vector-operator sparse PC fixtures with exact scalar DAG descent.
Not a lower-bound test or serializer of the historical tensor system.
"""
from random import Random
R=Random(3621)
Z=(0,0); X=(1,0); Y=(0,1)
A=[{X:1,Z:1},{X:1},{Y:1,(0,2):1}]
def add(*ps):
    z={}
    for p in ps:
        for m,c in p.items():
            z[m]=z.get(m,0)^c
            if not z[m]: del z[m]
    return z
def shift(p,x):return {(m[0]+(x==0),m[1]+(x==1)):c for m,c in p.items()}
def act(M,v):
    z=0
    while v:
        i=(v&-v).bit_length()-1;z^=M[i];v^=1<<i
    return z
def linear(M,p):return {m:w for m,v in p.items() if (w:=act(M,v))}
def embed(v,p):return {m:v for m,c in p.items() if c}
def check_vector(P,v,dim):
    for i,(p,k,a) in enumerate(P):
        assert all(0<c<2**dim for c in p.values())
        if k=='ax':assert p==embed(v,A[a[0]])
        elif k=='var':
            j,x=a;assert j<i and p==shift(P[j][0],x)
        else:
            j,k,M,N=a;assert j<i and k<i and len(M)==len(N)==dim
            assert all(0<=c<2**dim for c in M+N)
            assert p==add(linear(M,P[j][0]),linear(N,P[k][0]))
    assert set(P[-1][0])=={Z} and P[-1][0][Z]
def make(dim):
    v=R.randrange(1,2**dim)
    P=[(embed(v,p),'ax',(i,))for i,p in enumerate(A)]
    def mat():return tuple(R.getrandbits(dim)for _ in range(dim))
    for _ in range(5):
        j,k=R.randrange(len(P)),R.randrange(len(P));M,N=mat(),mat()
        P.append((add(linear(M,P[j][0]),linear(N,P[k][0])),'lin',(j,k,M,N)))
        x=R.randrange(2);j=len(P)-1
        P.append((shift(P[j][0],x),'var',(j,x)))
    M=mat()
    while act(M,v)==0:M=mat()
    P.append((add(linear(M,P[0][0]),linear(M,P[1][0])),'lin',(0,1,M,M)))
    check_vector(P,v,dim)
    return P,v

def descent(P,v,dim):
    piv={};basis=[]
    def reduce(a):
        mask=0
        while a:
            h=a.bit_length()-1
            if h not in piv:break
            b,w=piv[h];a^=b;mask^=w
        return a,mask
    def ins(a):
        b,w=reduce(a)
        if b:piv[b.bit_length()-1]=(b,w^(1<<len(basis)));basis.append(a)
    ins(v)
    for p,k,a in P:
        for c in p.values():ins(c)
    r=len(basis)
    assert r<=1+sum(len(p) for p,_,_ in P)
    for j in range(dim):ins(1<<j)
    def coord(a):
        b,w=reduce(a);assert not b;return w
    def project(p,i):return {m:1 for m,c in p.items()if coord(c)>>i&1}
    B=[(p,'ax',(j,))for j,p in enumerate(A)]
    B.append(({},'lin',(0,0,0,0)));zero=len(B)-1
    def plus(j,k):
        B.append((add(B[j][0],B[k][0]),'lin',(j,k,1,1)));return len(B)-1
    refs=[]
    for p,kind,a in P:
        rr=[]
        for i in range(r):
            if kind=='ax':j=a[0]if i==0 else zero
            elif kind=='var':
                s,x=a;j=refs[s][i];B.append((shift(B[j][0],x),'var',(j,x)));j=len(B)-1
            else:
                s,t,M,N=a;j=zero
                for c,b in enumerate(basis[:r]):
                    if coord(act(M,b))>>i&1:j=plus(j,refs[s][c])
                    if coord(act(N,b))>>i&1:j=plus(j,refs[t][c])
            assert B[j][0]==project(p,i)
            assert set(B[j][0])<=set(p)
            rr.append(j)
        refs.append(rr)
    term=coord(P[-1][0][Z]);i=(term&-term).bit_length()-1
    B=B[:refs[-1][i]+1];assert B[-1][0]=={Z:1}
    for i,(p,k,a)in enumerate(B):
        if k=='ax':assert p==A[a[0]]
        elif k=='var':j,x=a;assert j<i and p==shift(B[j][0],x)
        else:
            j,l,c,d=a;assert j<i and l<i
            assert p==add(B[j][0]if c else {},B[l][0]if d else {})
    old=set().union(*(set(p)for p,_,_ in P));new=set().union(*(set(p)for p,_,_ in B))
    # Include all original base axioms (already included in P fixture).
    assert new<=old
    return r,len(B),sum(len(p)for p,_,_ in B),len(P)*r
cases=lines=monos=coord=0
for d in (1,2,4,8,16,32,64,128):
    ranks=[]
    for _ in range(5):
        P,v=make(d);r,l,m,c=descent(P,v,d);ranks.append(r)
        cases+=1;lines+=l;monos+=m;coord+=c
    print('vector dimension',d,'span ranks',ranks)
# Noncommuting 2x2 matrices over F2 act by distinct left/right maps.
def mm(A,B):
    return sum((sum(((A>>(2*i+k))&1)*((B>>(2*k+j))&1) for k in range(2))%2)<<(2*i+j)
               for i in range(2)for j in range(2))
L=0b0010;U=0b0100
assert mm(L,U)!=mm(U,L)
checks=0
for a in range(16):
    left=tuple(mm(a,1<<j)for j in range(4));right=tuple(mm(1<<j,a)for j in range(4))
    for v in range(16):
        assert act(left,v)==mm(a,v) and act(right,v)==mm(v,a);checks+=2
# Physical Z/(2^k) residue coefficient reduction (unit target maps to 1).
ring=0
for k in range(1,7):
    q=2**k
    for a,b in [(R.randrange(q),R.randrange(q))for _ in range(60)]:
        assert ((a+b)%q)%2==(a%2)^(b%2)
        assert ((a*b)%q)%2==(a%2)*(b%2);ring+=2
print('vector proofs',cases,'scalar DAG lines',lines,'scalar monomials',monos,'coordinate tests',coord)
print('matrix left/right actions',checks,'even residue reductions',ring)
