"""Exact metadata-free inverse of the structuralTarget image (up to alpha)."""
from produce import *
from random import Random
from proof import forward,backward,actual_receipt

def recognize(K):
    try:D=S.rawparse(K)
    except (AssertionError,IndexError,ValueError):return None
    if D is None or N.encode_formula(D)!=tuple(K):return None
    n=S.width(D)
    if n%2:return None
    L=n//2
    if len(D)<L:return None
    front=D[:-L] if L else D;tail=D[-L:] if L else ()
    par=list(range(L))
    def root(i):
        while par[i]!=i:i=par[i]
        return i
    for i,c in enumerate(tail):
        if len(c)!=2 or c[0]!=(i,0) or c[1][1]!=1 or not 0<=c[1][0]<L:return None
        j=c[1][0];par[root(j)]=root(i)
    labels={};names=[]
    for i in range(L):
        a=root(i)
        if a not in labels:labels[a]=len(labels)
        names.append(labels[a])
    out=[];cur=[];i=0
    for c in front:
        if not c:
            if cur:return None
            out.append(());continue
        if cur and c==((L+i-1,0),):
            out.append(tuple(cur));cur=[];continue
        if i>=L:return None
        if cur:
            if len(c)!=3 or c[0]!=(L+i-1,0):return None
            c=c[1:]
        if len(c)!=2 or c[0][0]!=i or c[0][1] not in (0,1) or c[1]!=(L+i,1):return None
        cur.append((names[i],c[0][1]));i+=1
    if cur or i!=L:return None
    C=tuple(out)
    # Global next/wrap cycle order exactly rechecked; no arbitrary SCC
    # permutation is accepted as proof of structural image membership.
    if S.spec(C)[0]!=D:return None
    return C

def canon(C):
    names={};out=[]
    for c in C:
        a=[]
        for v,b in c:
            if v not in names:names[v]=len(names)
            a.append((names[v],b))
        out.append(tuple(a))
    return tuple(out)

def signed(C):return [tuple((v+1) if b else -(v+1) for v,b in c) for c in C]

def shback(l,n):
    # Original source clauses in backward receipt are unshifted.
    return l

def backward_splice(K,C,PC,last):
    F=N.encode_formula(C);P,refs=backward(C)
    assert actual_receipt(F,K,P,refs,True)
    mapped=[]
    for c,d in zip(PC.lines,PC.data):
        tag,*a=d
        if tag=='input':z=refs[a[0]]
        elif tag=='res':z=resolve(P,mapped[a[0]],mapped[a[1]],a[2])
        elif tag=='weak':z=weak(P,mapped[a[0]],c)
        else:raise AssertionError(tag)
        assert P.lines[z]==c
        mapped.append(z)
    r=mapped[last];assert P.checked([frozenset()],[r])
    return P,r

def control():
    rng=Random(2108);rejected=0;order_checks=0
    for _ in range(150):
        C=tuple(tuple((rng.randrange(0,15),rng.randrange(2)) for j in range(rng.randrange(0,5))) for i in range(rng.randrange(0,6)))
        K=N.encode_formula(S.spec(C)[0]);R=recognize(K)
        assert R==canon(C)
        A=ordered_clean(signed(C));B=ordered_clean(signed(R))
        assert len(A)==len(B)
        if A:
            assert decomposition(A)==decomposition(B)
            order_checks+=1
        if S.width(S.spec(C)[0]):
            D=list(S.spec(C)[0]);i,j=D[-1][0];D[-1]=((i,1),D[-1][1])
            assert recognize(N.encode_formula(D)) is None;rejected+=1
    print('metadata-free exact structural recognizer',150,'source fixtures,',rejected,'bad directed edges rejected,',order_checks,'alpha-invariant generated orders')
    Psrc,q,rows=S.compile_source(('start',),S.sparse_step)
    C0=[(1,2),(-1,2),(1,-2),(-1,-2)]
    for C in (C0,C0[:-1]):
        old=tuple(tuple((9*abs(l)-1,int(l>0)) for l in c) for c in C)
        F=N.encode_formula(old);K,t=S.native(Psrc,F);K=tuple(K)
        R=recognize(K);assert R==canon(old)
        z,w,P,out,st=solve(signed(R),S.width(R),cap=2,reduce=False)
        if z=='no':
            B,r=backward_splice(K,R,P,out[0]);assert not B.lines[r]
            print('recognized actual physical UNSAT K',len(K),'bits, steps',t,'original-coordinate width',S.width(R),'generated cut',st['width'],'backward ER splice rows',len(B.lines))
        else:
            F0=N.encode_formula(R);Q,refs=forward(R);assert actual_receipt(F0,K,Q,refs,False)
            assert N.raw_verify(K,S.forward(R,w))
            print('recognized actual physical SAT K',len(K),'bits, steps',t,'original-coordinate width',S.width(R),'generated cut',st['width'],'forward real witness PASS')
if __name__=='__main__':control()
