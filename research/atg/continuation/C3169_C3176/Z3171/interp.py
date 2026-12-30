"""Exact rank factors of binary finite-field multiplication tensors over
selected nonsplitting extensions. Fixed finite fixtures use trial division;
general construction assumes supplied relative irreducible factors."""
from itertools import product
from functools import reduce
from math import gcd
from random import Random
F={1:3,2:7,3:11,4:19,5:37,6:67}
class Field:
    def __init__(self,e):self.e=e;self.q=1<<e;self.f=F[e]
    def mul(self,a,b):
        z=0
        while b:
            if b&1:z^=a
            a<<=1;b>>=1
        while z.bit_length()>=self.f.bit_length():z^=self.f<<(z.bit_length()-self.f.bit_length())
        return z
    def pow(self,a,k):
        z=1
        while k:
            if k&1:z=self.mul(z,a)
            a=self.mul(a,a);k>>=1
        return z
    def inv(self,a):assert a;return self.pow(a,self.q-2)
    def add(self,a,b):return trim([(a[i]if i<len(a)else 0)^(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
    def scale(self,a,x):return trim([self.mul(a,v)for v in x])
    def pmul(self,a,b):
        if not a or not b:return []
        z=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):z[i+j]^=self.mul(x,y)
        return trim(z)
    def div(self,a,b):
        r=list(a);q=[0]*max(0,len(r)-len(b)+1);c=self.inv(b[-1])
        while len(r)>=len(b):
            dx=len(r)-len(b);u=self.mul(c,r[-1]);q[dx]=u
            for i,x in enumerate(b):r[dx+i]^=self.mul(u,x)
            trim(r)
        return trim(q),r
    def mod(self,a,b):return self.div(a,b)[1]
    def eval(self,a,t):
        z=0
        for x in reversed(a):z=self.mul(z,t)^x
        return z
    def dot(self,a,b):return reduce(int.__xor__,(self.mul(x,y)for x,y in zip(a,b)),0)
    def mv(self,A,v):return tuple(self.dot(a,v)for a in A)
    def invmat(self,A):
        n=len(A);R=[list(r)+[int(i==j)for j in range(n)]for i,r in enumerate(A)]
        for i in range(n):
            j=next(j for j in range(i,n)if R[j][i]);R[i],R[j]=R[j],R[i]
            R[i]=[self.mul(self.inv(R[i][i]),a)for a in R[i]]
            for j in range(n):
                if j!=i:
                    a=R[j][i];R[j]=[x^self.mul(a,y)for x,y in zip(R[j],R[i])]
        return tuple(tuple(row[n:])for row in R)
def trim(a):
    while a and a[-1]==0:a.pop()
    return a
def pad(a,n):return tuple(a)+tuple([0]*(n-len(a)))
def binary_poly(d):return [(F[d]>>i)&1 for i in range(d+1)]

def factors(K,d):
    g=gcd(K.e,d);j=d//g;f=binary_poly(d);result=[];rem=f
    if g==1:return [f]
    # Enumerating monic degree-j divisors is for these small fixed
    # fixtures only. By finite-field theory all factors irreducible of j.
    for coeff in product(range(K.q),repeat=j):
        p=list(coeff)+[1];q,r=K.div(rem,p)
        if not r:result.append(p);rem=q
        if rem==[1]:break
    assert rem==[1] and len(result)==g
    assert reduce(K.pmul,result,[1])==f
    return result

def interpolation(K,f):
    j=len(f)-1;m=2*j-1
    assert K.q>=m-1
    if j==1:return [((1,),(1,),(1,))]
    # Always use m-1 finite nodes plus infinity: even exact boundary
    # q=2j-2 is covered; all denominator differences are nonzero.
    points=list(range(m-1));L=[]
    infinity=reduce(K.pmul,([t,1]for t in points),[1])
    for t in points:
        a=reduce(K.pmul,([u,1]for u in points if u!=t),[1]);v=K.eval(a,t);assert v
        L.append(K.scale(K.inv(v),a))
    X=[]
    for t,a in zip(points,L):
        assert all(K.eval(a,u)==int(t==u)for u in points) and len(a)<m
        ev=tuple(K.pow(t,i)for i in range(j));X.append((ev,ev,pad(K.mod(a,f),j)))
    ev=tuple(int(i==j-1)for i in range(j));X.append((ev,ev,pad(K.mod(infinity,f),j)))
    assert len(X)==m
    # Independent actual product of all monomial basis pairs, exactly.
    for i,k in product(range(j),repeat=2):
        ans=pad(K.mod([0]*(i+k)+[1],f),j)
        got=tuple(reduce(int.__xor__,(K.mul(K.mul(x[i],y[k]),z[h])for x,y,z in X),0)for h in range(j))
        assert ans==got
    return X

def component(K,d):
    fs=factors(K,d);j=len(fs[0])-1;g=len(fs)
    # CRT remainder map E: polynomial coefficients to concatenated residues.
    E=tuple(zip(*[sum((pad(K.mod([0]*i+[1],f),j)for f in fs),())for i in range(d)]))
    A=K.invmat(E);ET=tuple(zip(*E));W=[]
    for k,f in enumerate(fs):
        for x,y,z in interpolation(K,f):
            add=lambda v:(0,)*(k*j)+v+(0,)*(d-(k+1)*j)
            W.append((K.mv(ET,add(x)),K.mv(ET,add(y)),K.mv(A,add(z))))
    assert len(W)==2*d-g
    return W

def tensor(d):
    k=Field(1);f=binary_poly(d)
    return tuple(pad(k.mod([0]*(i+j)+[1],f),d)[h]for i,j,h in product(range(d),repeat=3))
def build(K,ds):
    n=sum(ds);T=[0]*(n**3);W=[];offset=0
    for d in ds:
        t=tensor(d)
        for i,j,h in product(range(d),repeat=3):T[((i+offset)*n+j+offset)*n+h+offset]=t[(i*d+j)*d+h]
        for term in component(K,d):W.append(tuple((0,)*offset+x+(0,)*(n-offset-d)for x in term))
        offset+=d
    assert len(W)==2*n-sum(gcd(d,K.e)for d in ds)
    return tuple(T),tuple(W)
def check(K,T,W,n):
    S={}
    for u,v,w in W:
        for (i,a),(j,b),(h,c)in product(*[[(i,x)for i,x in enumerate(z)if x]for z in (u,v,w)]):
            p=(i*n+j)*n+h;S[p]=S.get(p,0)^K.mul(K.mul(a,b),c)
    assert all(S.get(p,0)==t for p,t in enumerate(T))

def main():
    # Irreducibility fixture control: all nonzero base field elements units.
    for e in F:
        K=Field(e);assert all(K.mul(a,K.inv(a))==1 for a in range(1,K.q))
    rng=Random(3171);cases=coords=words=mx=0
    for e,ds in [(2,(3,)),(3,(5,)),(3,(4,)),(4,(6,)),(3,(2,3,4)),(2,(1,2,3,6)),(2,(3,3)),(5,(6,4)),(3,(1,5))]:
        K=Field(e);n=sum(ds);T,W=build(K,ds);check(K,T,W,n)
        bits=bytes((a>>i)&1 for term in W for v in term for a in v for i in range(e))+b'\x01'
        assert len(bits)==3*n*len(W)*e+1
        data=tuple(sum(bits[i+j]<<j for j in range(e))for i in range(0,len(bits)-1,e));assert data==sum((sum(term,())for term in W),())
        # Actual mode transformation by independent invertible binary
        # row additions; apply to tensor coordinates and to all factors.
        V=list(T);U=list(W)
        for mode in range(3):
            for _ in range(2*n):
                i,j=rng.sample(range(n),2)
                for xyz in product(range(n),repeat=2):
                    a=list(xyz);a.insert(mode,i);b=list(xyz);b.insert(mode,j)
                    V[(a[0]*n+a[1])*n+a[2]]^=V[(b[0]*n+b[1])*n+b[2]]
                for k,term in enumerate(U):
                    v=list(term[mode]);v[i]^=v[j];u=list(term);u[mode]=tuple(v);U[k]=tuple(u)
        check(K,V,U,n);cases+=1;coords+=2*n**3;words+=2;mx=max(mx,len(bits))
        print('e',e,'field degrees',ds,'relative degrees',[d//gcd(e,d)for d in ds],'rank',len(W),'dense bits',n**3,'paid factor bits',len(bits),flush=True)
    print('exact CRT+interpolation cases',cases,'binary-coordinate rank controls',coords,'actual CP checks',words,'max packet bits',mx)
if __name__=='__main__':main()
