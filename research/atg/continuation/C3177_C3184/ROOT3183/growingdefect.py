"""Fixed-size identifiable blocks, linearly growing additive defect,
actual exact rank on both fields and literal diagonal restriction."""
from highpair import *
from exactgap import select
from centroid import slices,eye,inv,mm,add as badd,rank as brank
from exactgap import combine
def direct_blocks(q):
    b=8;n=b*q;t=2*q;d=4*q;k=9*q
    T0,W0,fixed0,full0=family(8,2)
    W=tuple(PW.embed(z,n,tuple(range(b*j,b*j+b))) for j in range(q)for z in W0)
    fixed=tuple(PW.embed(z,n,tuple(range(b*j,b*j+b)))for j in range(q)for z in fixed0)
    full=tuple(PW.embed(z,n,tuple(range(b*j,b*j+b)))for j in range(q)for z in full0)
    T=[0]*(n**3)
    for j in range(q):
        for x,y,z in product(range(b),repeat=3):
            T[((b*j+x)*n+b*j+y)*n+b*j+z]=T0[(x*b+y)*b+z]
    T=tuple(T);assert PW.cp(T,n,W,mul)and PW.cp(T,n,full,int.__and__)
    a0,b0=select(8,2);M0=slices(T0,8);Ai0=inv(combine(M0,a0));B0=mm(Ai0,combine(M0,b0))
    c0=next(i for i in range(b)if brank(badd(mm(B0,mm(Ai0,M0[i])),mm(mm(Ai0,M0[i]),B0)),b)==2)
    a=[b*j+i for j in range(q)for i in a0];bmask=[b*j+i for j in range(q)for i in b0];cmask=[b*j+c0 for j in range(q)]
    M=slices(T,n);A=combine(M,a);Ai=inv(A);B=mm(Ai,combine(M,bmask));C=mm(Ai,combine(M,cmask))
    detrank=brank(badd(mm(B,B),B),n);comm=brank(badd(mm(B,C),mm(C,B)),n)
    assert detrank==6*q and comm==2*q
    assert len(full)==n+(detrank+1)//2==11*q and len(W)==n+comm//2==k
    # fix every pair core and extra rank-one term, leaving exactly 2q
    # variable slots on diagonal 4q scalar coordinates.
    scalar=[b*j+i for j in range(q)for i in range(4,8)]
    idx={x:j for j,x in enumerate(scalar)};u=k-len(fixed);assert u==2*q
    oldT=PW.diag(d);_,old=NS.eqpoly(oldT,(d,)*3,u);_,eq=NS.eqpoly(T,(n,)*3,k)
    subs={}
    for l,mode,i in product(range(k),range(3),range(n)):
        v=l*3*n+mode*n+i
        subs[v]=((l*3*d+mode*d+idx[i],)if i in idx else 0)if l<u else fixed[l-u][mode*n+i]
    for z,(i,j,h) in enumerate(product(range(n),repeat=3)):
        want=set(old[(idx[i]*d+idx[j])*d+idx[h]])if i in idx and j in idx and h in idx else set()
        assert PW.specialize(eq[z],subs)==want
    for z in range(3*n*k):
        v=subs[z];want=set(old[d**3+v[0]])if isinstance(v,tuple)else set()
        assert PW.specialize(eq[n**3+z],subs)==want
    print('blocks',q,'n',n,'exact GF4/F2 rank',len(W),len(full),'commutator/detector rank',comm,detrank,'literal restriction rows',n**3+3*n*k,'remaining diagonal slots',u,flush=True)
if __name__=='__main__':
    for q in range(1,5):direct_blocks(q)
