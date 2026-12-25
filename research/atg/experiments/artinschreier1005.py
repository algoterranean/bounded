"""Finite exact tests of the E1005 sparse coefficient and field-norm constructions."""
import random, sympy as S
from matroid985 import explicit_support, coeff, conv

def add(a,b,p):
    c=a.copy()
    for n,x in b.items():c[n]=(c.get(n,0)+x)%p
    return {n:x for n,x in c.items() if x}

def sparsepow(a,i,L,p):
    b={0:1}
    for _ in range(i): b=conv(a,b,L,p)
    return b

def root_sparse(bm,p,L):
    u={}
    for e,x in bm.items():
        while e<=L:
            u[e]=(u.get(e,0)-x)%p;e*=p
    return {n:x for n,x in u.items() if x}

def root_dense_ref(bm,p,L):
    u=[0]*(L+1)
    for n in range(1,L+1):
        u[n]=((u[n//p] if n%p==0 else 0)-bm.get(n,0))%p
    return {i:x for i,x in enumerate(u) if x}

def eval_direct(P,vs,series,L,p):
    total={}
    for es,c in S.Poly(P,*vs,modulus=p).terms():
        term={es[0]:int(c)%p}
        for d,b in zip(es[1:],series):
            term=conv(term,sparsepow(b,d,L,p),L,p)
        total=add(total,term,p)
    return total

def red(F,W,Z,p,m,vs):
    P=S.Poly(F,*vs,modulus=p)
    while P.degree(W)>=p:
        data={}
        idx=vs.index(W); zi=vs.index(Z)
        for es,c in P.terms():
            if es[idx]<p:
                data[es]=data.get(es,0)+int(c);continue
            a=list(es);a[idx]-=p-1;a=tuple(a)
            b=list(es);b[idx]-=p;b[zi]+=m;b=tuple(b)
            data[a]=data.get(a,0)+int(c);data[b]=data.get(b,0)+int(c)
        P=S.Poly.from_dict(data,vs,modulus=p)
    return P.as_expr()

def main():
    t,B,U,A=S.symbols('t B U A')
    rng=random.Random(1005); checks=0; normchecks=0; supportchecks=0
    for p,m in [(2,3),(3,2),(3,4),(5,2)]:
        L=12000 if p<5 else 40000
        supp=explicit_support(p,1,1,L);b={e:1 for e in supp[0]};a={e:1 for e in supp[1]}
        bm=sparsepow(b,m,L,p);u=root_sparse(bm,p,L)
        assert u==root_dense_ref(bm,p,L);supportchecks+=L+1
        assert add(sparsepow(u,p,L,p),{n:-v for n,v in u.items()},p)==bm
        ups=[sparsepow(u,i,L,p) for i in range(p)]
        for _ in range(10):
            F=sum(rng.randrange(1,p)*t**rng.randrange(4)*A**rng.randrange(3)*B**rng.randrange(3)*U**rng.randrange(p+2) for _ in range(4))
            direct=eval_direct(F,(t,A,B,U),[a,b,u],L,p)
            reduced=S.Poly(red(F,U,B,p,m,(t,A,B,U)),t,A,B,U,modulus=p)
            ns=set([rng.randrange(L+1) for _ in range(8)]+list(direct))
            for n in ns:
                dp=0
                for es,c in reduced.terms():
                    tx,aa,bb,uu=es
                    for e,w in ups[uu].items():
                        if tx+e<=n:dp+=int(c)*w*coeff(p,1,1,(bb,aa),n-tx-e)
                assert dp%p==direct.get(n,0); checks+=1
        for trial in range(6):
            Q=(U+B**m) if trial==0 else (t*B+U**rng.randrange(1,p)+rng.randrange(1,p)*t**2*B**rng.randrange(1,3))
            Q=S.Poly(red(Q,U,B,p,m,(t,B,U)),t,B,U,modulus=p)
            matrix=[]
            for j in range(p):
                col=S.Poly(red(Q.as_expr()*U**j,U,B,p,m,(t,B,U)),U)
                matrix.append([col.nth(i) for i in range(p)])
            M=S.Matrix(matrix).T
            D=S.Poly(M.det(),t,B,modulus=p).as_expr()
            assert D!=0
            V=sum(M.adjugate()[i,0]*U**i for i in range(p))
            assert red(Q.as_expr()*V-D,U,B,p,m,(t,B,U))==0
            qvals=eval_direct(Q.as_expr(),(t,B,U),[b,u],L,p)
            dvals=eval_direct(D,(t,B),[b],L,p)
            assert qvals and dvals and min(qvals)<=min(dvals)
            normchecks+=1
    print(f'PASS {supportchecks} Frobenius-root coefficients vs recursive reference; {checks} reduced nonlinear binary coefficient checks; {normchecks} actual polynomial norm-adjugate identities and valuation controls')

if __name__=='__main__':main()
