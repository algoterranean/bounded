"""Finite actual nonlinear substitutions, coefficient DP, and Ingleton restrictions."""
import itertools, random, sympy as S
from matroid985 import explicit_support, coeff, conv

def add(a,b,p):
    out=a.copy()
    for i,x in b.items():out[i]=(out.get(i,0)+x)%p
    return {i:x for i,x in out.items() if x}

def eval_direct(P,vars_,series,L,p):
    out={}
    for exps,c in S.Poly(P,*vars_,modulus=p).terms():
        term={exps[0]:int(c)%p}
        for ss,d in zip(series,exps[1:]):
            for _ in range(d):term=conv(term,ss,L,p)
        out=add(out,term,p)
    return out

def modrank(a,p):
    a=[[x%p for x in row] for row in a]; k=0
    for i in range(len(a[0])):
        hit=next((j for j in range(k,len(a)) if a[j][i]),None)
        if hit is None:continue
        a[k],a[hit]=a[hit],a[k]; u=pow(a[k][i],-1,p)
        a[k]=[(v*u)%p for v in a[k]]
        for j in range(k+1,len(a)):
            u=a[j][i];a[j]=[(v-u*w)%p for v,w in zip(a[j],a[k])]
        k+=1
        if k==len(a):break
    return k

def main():
    rng=random.Random(995); checks=0; certificates=0; ranks=0
    X,A,B,Y=S.symbols('X A B Y')
    for p in [2,3]:
        r=s=1; L=1200
        sup=explicit_support(p,r,s,L)
        bv={i:1 for i in sup[0]}; av={i:1 for i in sup[1]}
        f=B+B**2+X*B**3+X**2
        fv=eval_direct(f,(X,B),[bv],L,p)
        cv=add(av,fv,p)
        for _ in range(16):
            P=sum(rng.randrange(1,p)*X**rng.randrange(3)*Y**rng.randrange(4) for _ in range(6))
            result=eval_direct(P,(X,Y),[cv],L,p)
            Q=S.Poly(P.subs(Y,A+f),X,A,B,modulus=p)
            for n in set(list(result)+[rng.randrange(L+1) for _ in range(10)]):
                actual=sum(int(c)*coeff(p,r,s,(e[2],e[1]),n-e[0]) for e,c in Q.terms())%p
                assert actual==result.get(n,0);checks+=1
    # A full relation certificate for the Ingleton graph, with genuine polynomial shifts.
    x,y,z=S.symbols('x y z'); ys=S.symbols('u:11')
    fs=(x,y,z,x*y,x*z,y*z,x+y,x+z,y+z,x*y*z,x+y+z)
    F=tuple(f.subs({x:ys[0],y:ys[1],z:ys[2]}, simultaneous=True) for f in fs)
    GB=S.groebner([ys[i]-F[i] for i in range(3,11)],*ys,X,modulus=2,order='grlex')
    shifts=tuple(X**(i+1)+X**(i+2) for i in range(11))
    for _ in range(30):
        # Create actual ideal relation with nonconstant quotient, and a separate nonrelation.
        g=list(GB.polys)
        target=sum((X**rng.randrange(4)+ys[rng.randrange(11)])*rng.choice(g).as_expr() for _ in range(3))
        if rng.randrange(2):target+=ys[0]**2+X
        P=S.Poly(target.subs(dict(zip(ys,[u-a for u,a in zip(ys,shifts)])),simultaneous=True),*ys,X,modulus=2).as_expr()
        Pplus=S.Poly(P.subs(dict(zip(ys,[u+a for u,a in zip(ys,shifts)])),simultaneous=True),*ys,X,modulus=2).as_expr()
        H,rem=GB.reduce(Pplus)
        assert S.Poly(Pplus-rem-sum(h*g.as_expr() for h,g in zip(H,GB.polys)),*ys,X,modulus=2).is_zero
        sub=S.Poly(Pplus.subs(dict(zip(ys,fs)),simultaneous=True),x,y,z,X,modulus=2)
        assert (rem==0)==sub.is_zero
        certificates+=1
    vs=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
    diffs=[]
    for J in itertools.combinations(range(7),3):
        mat=[list(vs[i]) for i in J]
        disc=modrank(mat,2)
        rational=S.Matrix(mat).rank()
        # Fano linear independence and monomial independence by pairwise distinct exponents.
        if disc!=rational:diffs.append(J)
        ranks+=1
    assert diffs==[(3,4,5)]
    print(f'PASS {checks} actual nonlinear coefficient-DP checks, {certificates} shifted Gröbner memberships and quotient identities, {ranks} Fano/non-Fano rank comparisons (unique relaxed line).')

if __name__=='__main__': main()
