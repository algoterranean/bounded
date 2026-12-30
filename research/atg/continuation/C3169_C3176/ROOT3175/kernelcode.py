"""Exact Kruskal-rank computation with supplied low-nullity factor matrices,
and explicit compatible Frobenius-paired code constructions of excess >1."""
from identifiable import *
sys.path.insert(0,str(base/'C3161_C3168/ROOT3167'))
from extension import ker4,mv4,sc4,add4,tr4
from centroid import ker,rowbits,bits as bbits

def kruskal_by_kernel(A,k,cap):
    B=ker4(A,k)
    if len(B)>cap:return None,0
    if not B:return k,0
    d=k+1;checks=0
    for c in product(range(4),repeat=len(B)):
        if not any(c):continue
        v=tuple(xor(mul(c[i],B[i][j])for i in range(len(B)))for j in range(k))
        d=min(d,sum(x!=0 for x in v));checks+=1
    return d-1,checks

def check_word_kernel(T,d,W,cap):
    k=len(W)
    if cp_array(W,d)!=tuple(T):return 'guard',None,0
    off=0;kr=[];checks=0
    for dim in d:
        A=[tuple(w[off+i]for w in W)for i in range(dim)]
        r,c=kruskal_by_kernel(A,k,cap);checks+=c
        if r is None:return 'guard',None,checks
        kr.append(r);off+=dim
    if sum(kr)<2*k+2:return 'guard',tuple(kr),checks
    N=tuple(normalize(w,d)for w in W)
    assert None not in N and sorted(N)==sorted(square(w)for w in N)
    return ('no' if any(square(w)!=w for w in N)else 'yes'),tuple(kr),checks

def orbit_code(c):
    # Parity-check columns all nonzero F4^c vectors. Frobenius maps them by a
    # permutation, so its kernel has a binary basis of fixed orbit vectors.
    cols=[v for v in product(range(4),repeat=c)if any(v)]
    H=tr4(cols);k=len(cols);index={v:i for i,v in enumerate(cols)}
    perm=[index[square(v)]for v in cols]
    J=[]
    for i,j in enumerate(perm):
        if j<i:continue
        if i==j:J.append(tuple(int(h==i)for h in range(k)))
        else:
            J.append(tuple(int(h in (i,j))for h in range(k)))
            J.append(tuple(2 if h==i else 3 if h==j else 0 for h in range(k)))
    assert len(J)==k and all(tuple(square(w)[j]for j in perm)==w for w in J)
    assert rank4rows(J,k)==k
    Hj=tuple(mv4(H,w)for w in J)
    assert all(x<2 for w in Hj for x in w)
    binaryH=[rowbits(row)for row in zip(*Hj)]
    K=ker(binaryH,k);assert len(K)==k-c
    U=[tuple(xor(J[i][j]for i in range(k)if a>>i&1)for j in range(k))for a in K]
    assert all(not any(mv4(H,w))for w in U)
    assert rank4rows(U,k)==k-c
    assert all(tuple(square(w)[j]for j in perm)==w for w in U)
    V=tr4(U);W=tuple(v*3 for v in V)
    return W,perm

def main():
    for c in (2,3):
        W,perm=orbit_code(c);k=len(W);n=len(W[0])//3;A=tr4([w[:n]for w in W])
        kr,checked=kruskal_by_kernel(A,k,c)
        assert kr==3*4**(c-1)-1 and 3*kr>=2*k+2 and k-n==c
        print('orbit check code nullity',c,'columns',k,'mode',n,'exact Kruskal',kr,'kernel words',checked,'paired orbits',sum(i<j for i,j in enumerate(perm)),flush=True)
        # Pay the complete actual tensor for c=2; c=3 verifies actual columns,
        # kernel and Frob pairing (binary tensor follows externally, no claim
        # entire dense 60³ equation replay in this control).
        if c==2:
            T=cp_array(W,(n,)*3)
            assert all(x<2 for x in T)
            assert concise(T,n)
            status,krs,ct=check_word_kernel(T,(n,)*3,W,c)
            assert status=='no' and krs==(kr,)*3
            print('actual orbit-code binary dense bits',len(T),'supplied GF4 word bits',len(PW.pack4(W)),'three-mode kernel-word checks',ct)
    for n,t in ((4,1),(8,2),(12,3),(16,4)):
        T,W,_,_=family(n,t)
        st,kr,ct=check_word_kernel(T,(n,)*3,W,1)
        assert st=='no' and kr==(n,)*3
        print('actual defect-one kernel certificate',n,t,kr,ct)

if __name__=='__main__':main()
