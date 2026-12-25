"""Finite controls for G964: moments, critical rank-r sections, simple rational-arc cases."""
from random import Random
import numpy as np
from sympy.polys.fields import field
from sympy import GF

rng=Random(964)
counts={"moment_nonzero":0,"critical_sections":0,"planted_rank":0,"rational_arc":0}
def rank(A,p):
    A=np.array(A,dtype=np.int64).copy()%p
    m,n=A.shape; j=0
    for k in range(n):
        h=next((i for i in range(j,m) if A[i,k]),None)
        if h is None: continue
        A[[h,j]]=A[[j,h]]
        A[j]=A[j]*pow(int(A[j,k]),-1,p)%p
        factors=A[:,k].copy(); factors[j]=0
        A=(A-factors[:,None]*A[j][None,:])%p
        j+=1
        if j==m: break
    return j
def solve(A,b,p):
    A=np.column_stack([A,b]).astype(np.int64)%p
    n=len(b)
    for k in range(n):
        h=next(i for i in range(k,n) if A[i,k])
        A[[k,h]]=A[[h,k]]
        A[k]=A[k]*pow(int(A[k,k]),-1,p)%p
        factors=A[:,k].copy(); factors[k]=0
        A=(A-factors[:,None]*A[k][None,:])%p
    return A[:,-1]
def diags(m,b):
    return [[(i,t-i) for i in range(m) if 0<=t-i<b] for t in range(m+b-1)]
for r,p in ((2,5),(3,7),(4,11)):
    b=2*r
    for m in (r,r+2,8+r):
        ds=diags(m,b)
        assert sum(min(r,len(d)) for d in ds)==r*(m+b-r)
        for _ in range(30):
            Y=np.zeros((m,b),dtype=np.int64)
            for d in ds:
                h=min(r,len(d))
                if len(d)==h: continue
                V=np.array([[pow(j,k,p) for i,j in d] for k in range(h)])
                free=np.array([rng.randrange(p) for _ in d[h:]])
                z=solve(V[:,:h],(-V[:,h:]@free)%p,p)
                vals=np.r_[z,free]
                for (i,j),v in zip(d,vals):Y[i,j]=v
                assert np.all(V@vals%p==0)
            if np.any(Y):
                assert rank(Y,p)>r
                counts["moment_nonzero"]+=1
    for q,N in ((2,2),(3,2),(2,4)):
        X=[rng.randrange(2) for _ in range(N)]
        a0=1+q*(N+1); a=r*a0; m=a-r
        M=np.zeros((m,a),dtype=np.int64)
        H=np.zeros((a,r),dtype=np.int64)
        for k in range(r):
            c=k*a0; l=k*(a0-1); H[c,k]=1
            for j in range(q):
                M[l+j,c+1+j]=1; M[l+j,c]=-int(j==0)
            path=0
            H[c+1,k]=1
            for t,xt in enumerate(X):
                for j in range(q):
                    row=l+(t+1)*q+j
                    M[row,c+1+(t+1)*q+j]=1
                    M[row,c+1+t*q+(j-xt)%q]=-1
                path=(path+xt)%q
                H[c+1+(t+1)*q+path,k]=1
        assert rank(M,p)==m and np.all(M@H%p==0)
        W=np.column_stack([H,np.zeros_like(H)])
        L=[]
        for d in diags(m,b):
            for h in range(min(r,len(d))):
                eq=np.zeros((a,b),dtype=np.int64)
                for i,j in d: eq[:,j]=(eq[:,j]+pow(j,h,p)*M[i])%p
                L.append(eq.ravel())
        assert len(L)==r*a
        for i in range(r):
            for j in range(r):
                if i!=j:
                    eq=np.zeros((a,b),dtype=np.int64);eq[i*a0,j]=1;L.append(eq.ravel())
        for j in range(r-1):
            eq=np.zeros((a,b),dtype=np.int64);eq[0,r+j]=1;L.append(eq.ravel())
        L=np.array(L,dtype=np.int64)
        assert len(L)==r*(a+r)-1 and rank(L,p)==len(L) and np.all(L@W.ravel()%p==0)
        counts["critical_sections"]+=1
        assert rank(W,p)==r
        counts["planted_rank"]+=1
    # Rational split regular/Jordan and singular diagonal examples, t=epsilon.
    FF,t=field('t',GF(p))
    Z=FF.zero; ONE=FF.one
    def mprod(A,B):return [[sum((x*y for x,y in zip(row,col)),Z) for col in zip(*B)] for row in A]
    def eye():return [[ONE if i==j else Z for j in range(r)] for i in range(r)]
    def val(x):
        if not x:return 10**9
        return min(k[0] for k in x.numer)-min(k[0] for k in x.denom)
    def series(x,shift,K):
        if not x:return [0]*(K+1)
        nu={k[0]:int(v)%p for k,v in dict(x.numer).items()}
        de={k[0]:int(v)%p for k,v in dict(x.denom).items()}
        h=min(de); de={k-h:v for k,v in de.items()}
        nu={k+shift-h:v for k,v in nu.items()}
        assert min(nu)>=0
        v=[]
        for n in range(K+1):
            v.append((nu.get(n,0)-sum(de.get(j,0)*v[n-j] for j in range(1,n+1)))*pow(de[0],-1,p)%p)
        return v
    for singular in (False,True):
        C0=[[int(i==j and (not singular or i!=0)) for j in range(r)] for i in range(r)]
        D0=[[int(i==j)*(i+1 if singular else 1)+int(not singular and j==i+1) for j in range(r)] for i in range(r)]
        C=[[FF(C0[i][j])+(t if i==j else Z) for j in range(r)] for i in range(r)]
        D=[[FF(D0[i][j])+(i*t if i==j else Z) for j in range(r)] for i in range(r)]
        M=[[D[i][j]/C[j][j] for j in range(r)] for i in range(r)]
        lamb=[M[i][i] for i in range(r)]
        assert len(set(lamb))==r
        terms=[]
        for i in range(r):
            P=eye()
            for j in range(r):
                if i==j:continue
                F0=[[(M[u][v]-(lamb[j] if u==v else Z))/(lamb[i]-lamb[j]) for v in range(r)] for u in range(r)]
                P=mprod(P,F0)
            R=mprod(P,C)
            u,v=min(((u,v) for u in range(r) for v in range(r) if R[u][v]),key=lambda ij:val(R[ij[0]][ij[1]]))
            aa=[R[j][v] for j in range(r)]; bb=[R[u][j]/R[u][v] for j in range(r)]
            assert all(val(z)>=0 for z in bb)
            terms.append((aa,[ONE,lamb[i]],bb))
        sa=max(0,-min(val(z) for aa,_,_ in terms for z in aa))
        sb=max(0,-min(val(z) for _,mm,_ in terms for z in mm))
        K=sa+sb
        out=np.zeros((K+1,r,2,r),np.int64)
        for aa,mm,bb in terms:
            a1=np.array([series(z,sa,K) for z in aa])
            b1=np.array([series(z,sb,K) for z in mm])
            c1=np.array([series(z,0,K) for z in bb])
            for i in range(K+1):
                for j in range(K+1-i):
                    for k in range(K+1-i-j):
                        out[i+j+k]=(out[i+j+k]+np.einsum('a,b,c->abc',a1[:,i],b1[:,j],c1[:,k]))%p
        target=np.stack([C0,D0],axis=1)%p
        assert np.all(out[:K]==0) and np.array_equal(out[K],target)
        counts["rational_arc"]+=1
print("PASS",counts)
