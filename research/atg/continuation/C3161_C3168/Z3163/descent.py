"""Exact Galois orbit classification from actual concise binary tensor and
supplied F4 rank-n CP word. No search over 2^n slice combinations."""
from itertools import product
from functools import reduce
from random import Random

def mul(a,b):
    return ((a&1)*(b&1)^((a>>1)*(b>>1))) | (((a&1)*(b>>1)^((a>>1)*(b&1))^((a>>1)*(b>>1)))<<1)
def inv(a):
    if not a:raise ValueError('zero inversion')
    return mul(a,a)
def sq(a):return mul(a,a)
def xor(v):return reduce(int.__xor__,v,0)
def mv(A,u):return tuple(xor(mul(a,b)for a,b in zip(r,u))for r in A)
def trans(A):return tuple(zip(*A))
def inverse(A):
    n=len(A);a=[list(r)+[int(i==j)for j in range(n)]for i,r in enumerate(A)]
    for j in range(n):
        p=next((i for i in range(j,n)if a[i][j]),None)
        if p is None:raise ValueError('singular factor matrix')
        a[p],a[j]=a[j],a[p];s=inv(a[j][j]);a[j]=[mul(s,x)for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                s=a[i][j];a[i]=[x^mul(s,y)for x,y in zip(a[i],a[j])]
    return tuple(tuple(r[n:])for r in a)
def cp(n,W):
    S={}
    for u,v,w in W:
        for (i,a),(j,b),(k,c) in product(*[[(i,x)for i,x in enumerate(z)if x]for z in (u,v,w)]):
            key=(i*n+j)*n+k;S[key]=S.get(key,0)^mul(mul(a,b),c)
    return tuple(S.get(p,0)for p in range(n**3))
def scale(a,u):return tuple(mul(a,x)for x in u)
def add(u,v):return tuple(x^y for x,y in zip(u,v))
def transform(W,mats):return tuple(tuple(mv(A,u)for A,u in zip(mats,term))for term in W)
def pack(W):return bytes((x>>i)&1 for word in W for u in word for x in u for i in range(2))+b'\x01'
def decode(n,w):
    if len(w)!=6*n*n+1 or w[-1]!=1 or any(x not in (0,1)for x in w):raise ValueError('bad packet')
    u=tuple(w[i]+2*w[i+1]for i in range(0,len(w)-1,2))
    return tuple(tuple(u[(3*l+j)*n:(3*l+j+1)*n]for j in range(3))for l in range(n))

def classify(T,n,packet):
    if len(T)!=n**3 or any(x not in (0,1)for x in T):raise ValueError('bad binary tensor')
    W=decode(n,packet)
    if cp(n,W)!=T:raise ValueError('bad CP witness')
    # Full concision plus n terms means these three matrices invertible;
    # physically test, rejecting uncertified nonconcise inputs.
    for j in range(3):inverse(trans([term[j]for term in W]))
    normalized=[]
    for u,v,w in W:
        a=next(x for x in u if x);b=next(x for x in v if x)
        normalized.append((scale(inv(a),u),scale(inv(b),v),scale(mul(a,b),w)))
    keys={(u,v):i for i,(u,v,w)in enumerate(normalized)}
    assert len(keys)==n
    pi=[]
    for u,v,w in normalized:
        i=keys[tuple(map(sq,u)),tuple(map(sq,v))]
        assert normalized[i][2]==tuple(map(sq,w));pi.append(i)
    assert all(pi[pi[i]]==i for i in range(n))
    fixed=[i for i in range(n)if pi[i]==i];pairs=[(i,pi[i])for i in range(n)if i<pi[i]]
    cols=[[],[],[]]
    for i in fixed:
        for j in range(3):cols[j].append(normalized[i][j])
    for i,l in pairs:
        for j in range(3):
            u=normalized[i][j];v=normalized[l][j]
            p=add(u,v);q=add(scale(3,u),scale(2,v))
            assert add(q,scale(2,p))==u and add(q,scale(3,p))==v
            # Third basis change inverse of L=[[1,1],[1,0]]:
            # [q,p] · [[0,1],[1,1]] = [p,q+p].
            cols[j].extend([p,add(q,p)] if j==2 else [q,p])
    basis=tuple(trans(c)for c in cols)
    assert all(x in (0,1)for A in basis for row in A for x in row)
    back=tuple(inverse(A)for A in basis)
    canon=transform(W,back);S=cp(n,canon)
    s=len(fixed);t=len(pairs);assert s+2*t==n
    M=(1,0,0,1,0,1,1,1)
    target=[0]*(n**3)
    for i in range(s):target[(i*n+i)*n+i]=1
    for l in range(t):
        o=s+2*l
        for i,j,k in product(range(2),repeat=3):target[((i+o)*n+j+o)*n+k+o]=M[4*i+2*j+k]
    assert S==tuple(target)
    # Actual exact n+t binary decomposition by component rank3 witness.
    X=[]
    for i in range(s):X.append((tuple(int(j==i)for j in range(n)),)*3)
    W3=((0,1,0,1,1,0),(1,1,1,1,0,1),(1,0,1,0,1,1))
    for l in range(t):
        o=s+2*l
        for w in W3:X.append(tuple((0,)*o+w[2*j:2*j+2]+(0,)*(n-o-2)for j in range(3)))
    Y=transform(X,basis);assert len(Y)==n+t and cp(n,Y)==T
    return s,t,basis,Y

def fixture(s,t,rng):
    n=s+2*t;W=[]
    for i in range(s):W.append((tuple(int(j==i)for j in range(n)),)*3)
    W4=((1,2,3,1,1,2),(1,3,2,1,1,3))
    for l in range(t):
        o=s+2*l
        for w in W4:W.append(tuple((0,)*o+w[2*j:2*j+2]+(0,)*(n-o-2)for j in range(3)))
    mats=[]
    for _ in range(3):
        A=[[int(i==j)for j in range(n)]for i in range(n)]
        if n>=2:
            for q in range(6*n):
                i,j=rng.sample(range(n),2);A[i]=[a^b for a,b in zip(A[i],A[j])]
        mats.append(tuple(map(tuple,A)))
    W=transform(W,mats);T=cp(n,W);assert all(x in (0,1)for x in T)
    altered=[]
    for u,v,w in W:
        a=rng.randint(1,3);b=rng.randint(1,3)
        altered.append((scale(a,u),scale(b,v),scale(inv(mul(a,b)),w)))
    rng.shuffle(altered);return T,pack(altered)

if __name__=='__main__':
    rng=Random(3163);checks=bits=mutations=0;largest=0
    for n in range(1,11):
        for t in range(n//2+1):
            s=n-2*t
            for _ in range(4):
                T,w=fixture(s,t,rng);a,b,B,Y=classify(T,n,w);assert(a,b)==(s,t)
                checks+=1;bits+=len(T);largest=max(largest,len(w))
                bad=bytearray(w);bad[0]^=1
                try:classify(T,n,bad)
                except ValueError:mutations+=1
                else:raise AssertionError('altered accepted')
    print('exact actual classification cases',checks,'dense coordinate checks',bits,'mutations rejected',mutations,'max paid GF4 packet bits',largest)
