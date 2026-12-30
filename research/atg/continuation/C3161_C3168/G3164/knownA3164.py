"""Square binary rank-n witness or full IPS with supplied invertible slice combination."""
from saturated3164 import *

def comm_ips(T,n,aslices,b,c,i,j):
    C=S.DAG(2*3*n*n+n**3);L=3*n*n;N=n**3;X=C.X;Y=X[L:L+N]
    # hoist selected third sums once instead of duplicate per coordinate.
    def sl(hs):
        t=[C.sum(X[l*3*n+2*n+h]for h in hs)for l in range(n)]
        return [[C.sum(C.mul(C.mul(X[l*3*n+a],X[l*3*n+n+b]),t[l])for l in range(n))for b in range(n)]for a in range(n)]
    def residual(A,hs):
        return [[C.add(A[a][b],C.sum(Y[(a*n+b)*n+h]for h in hs))for b in range(n)]for a in range(n)]
    A,B,E=sl(aslices),sl([b]),sl([c])
    A1,B1,E1=residual(A,aslices),residual(B,[b]),residual(E,[c])
    def h(A,B,E):
        p=[row+[E[a][j]] for a,row in enumerate(A)]+[B[i][:]+[C.z]]
        q=[row+[B[a][j]] for a,row in enumerate(A)]+[E[i][:]+[C.z]]
        return C.add(C.det(p),C.det(q))
    C.add(h(A1,B1,E1),h(A,B,E))
    pkt=S.choose_field(C.G)
    assert S.parse_packet(pkt,(n,n,n),n)
    return pkt

def independent(vs):
    piv={};out=[]
    for v in vs:
        a=bits(v)
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;out.append(v);break
    return out
def bmv(A,v):return [sx(a*b for a,b in zip(row,v))for row in A]
def bisplit(Ms,n):
    groups=[identity(n)]
    for B in Ms:
        nxt=[]
        for base in groups:
            v1=[bmv(B,v)for v in base]
            v0=[[x^y for x,y in zip(v,w)]for v,w in zip(base,v1)]
            for L in (v0,v1):
                P=independent(L)
                if P:nxt.append(P)
        groups=nxt
    cols=sum(groups,[]);assert len(cols)==n
    Q=list(map(list,zip(*cols)));Qi=binary_inv(Q);assert Qi
    return Q,Qi

def compile_known_A(T,n,aslices):
    if type(n)is not int or n<1 or len(T)!=n**3 or any(v not in (0,1)for v in T):return None
    if not aslices or any(type(h)is not int or not 0<=h<n for h in aslices)or len(set(aslices))!=len(aslices):return None
    A=[[sx(T[(i*n+j)*n+h]for h in aslices)for j in range(n)]for i in range(n)]
    Ai=binary_inv(A)
    if Ai is None:return None
    Tn=bytes(sx(Ai[i][l]*T[(l*n+j)*n+h]for l in range(n))for i,j,h in product(range(n),repeat=3))
    Ms=[[[Tn[(i*n+j)*n+h]for j in range(n)]for i in range(n)]for h in range(n)]
    def pull(p):
        assert p is not None
        q=S.env['pullback']((n,n,n),n,(Ai,identity(n),identity(n)),p)
        assert q is not None
        return q
    for h,B in enumerate(Ms):
        B2=matrix_mul(B,B,lambda a,b:a&b)
        bad=next(((i,j)for i,j in product(range(n),repeat=2)if B2[i][j]!=B[i][j]),None)
        if bad is not None:return 'no-idem',pull(S.compile_ips(Tn,(n,n,n),n,aslices,h,*bad))
    for h in range(n):
        for l in range(h):
            B,E=Ms[h],Ms[l]
            p=matrix_mul(B,E,lambda a,b:a&b);q=matrix_mul(E,B,lambda a,b:a&b)
            bad=next(((i,j)for i,j in product(range(n),repeat=2)if p[i][j]!=q[i][j]),None)
            if bad is not None:return 'no-comm',pull(comm_ips(Tn,n,aslices,h,l,*bad))
    Q,Qi=bisplit(Ms,n)
    eig=[matrix_mul(matrix_mul(Qi,B,lambda a,b:a&b),Q,lambda a,b:a&b)for B in Ms]
    assert all(B[i][j]==0 for B in eig for i,j in product(range(n),repeat=2)if i!=j)
    U=matrix_mul(A,Q,lambda a,b:a&b);out=[]
    for l in range(n):
        out.extend(U[i][l]for i in range(n));out.extend(Qi[l]);out.extend(B[l][l]for B in eig)
    assert cp(T,n,out,lambda a,b:a&b)
    return 'yes',bytes(out+[1])
