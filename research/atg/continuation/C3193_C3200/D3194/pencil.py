from itertools import product
def rank(rows):
    piv={}
    for a in rows:
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    return len(piv)
def inverse(A):
    n=len(A);P=[v|(1<<(n+i))for i,v in enumerate(A)]
    for i in range(n):
        j=next((j for j in range(i,n)if (P[j]>>i)&1),None)
        if j is None:return None
        P[i],P[j]=P[j],P[i]
        for j in range(n):
            if j!=i and (P[j]>>i)&1:P[j]^=P[i]
    return [v>>n for v in P]
def mul(A,B):
    out=[]
    for a in A:
        p=0
        while a:
            b=a&-a;a^=b;p^=B[b.bit_length()-1]
        out.append(p)
    return out
def xor(A,B):return [a^b for a,b in zip(A,B)]
def forbenius(Ai,B):
    H=mul(Ai,B)
    return rank(xor(mul(H,H),H))
def actual_slices(R):
    a,b,c=R.dim;assert a==b
    S=[[0]*a for _ in range(c)];count=0
    for h,(rs,cs)in enumerate(R.matrices):
        for i,j in product(rs,cs):
            assert R.T[(i*b+j)*c+h]==1
            S[h][i]|=1<<j;count+=1
    for p,x in enumerate(R.constants):
        if x:
            i,j=divmod(p,b);assert R.T[p*c+c-1]==1
            S[-1][i]|=1<<j;count+=1
    assert count==sum(R.T)
    return S
def combo(S,mask):
    A=[0]*len(S[0])
    for h,b in enumerate(mask):
        if b:A=xor(A,S[h])
    return A
def block_scalar(A,bits):
    n=len(A)
    return list(A)+[(v<<(n+i))for i,v in enumerate(bits)]
def row_mask(M,n):
    return [sum(v<<j for j,v in enumerate(M[i*n:(i+1)*n]))for i in range(n)]
