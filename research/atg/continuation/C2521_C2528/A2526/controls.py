"""Constructive actual row/column rank basis using mixed-order Boolean search."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
# Reuse the actual A2518 chain-ring Boolean identity extractor definitions,
# without executing its separate finite fixture tests.
src=C/"C2513_C2520/A2518/controls.py"
scope={"__file__":str(src)}
exec(src.read_text().split("rng=random.Random(2518)")[0],scope)
Prog=scope["Prog"];combine=scope["combine"];witness=scope["witness"]
Q=scope["Q"]
def dot(a,b,p):return sum(x*y for x,y in zip(a,b))%p
def mm(A,B,p):return [[dot(r,c,p) for c in zip(*B)] for r in A]
def eye(r):return [[int(i==j) for j in range(r)] for i in range(r)]
def inverse(A,p):
    n=len(A)
    G=[list(r)+id for r,id in zip(A,eye(n))]
    for i in range(n):
        j=next((j for j in range(i,n) if G[j][i]%p),None)
        assert j is not None
        G[i],G[j]=G[j],G[i];k=pow(G[i][i],-1,p)
        G[i]=[x*k%p for x in G[i]]
        for j in range(n):
            if j!=i:
                k=G[j][i]
                G[j]=[(x-k*y)%p for x,y in zip(G[j],G[i])]
    return [r[n:] for r in G]

def remove_fixed(T,ass,p):
    r=len(T.init);C=eye(r);mats={};order=[]
    for i in T.order:
        if i in ass:C=mm(T.mats[i][ass[i]],C,p)
        else:
            mats[i]=tuple(mm(T.mats[i][b],C,p) for b in (0,1))
            order.append(i);C=eye(r)
    row=tuple(mm([list(T.row)],C,p)[0])
    return Prog(tuple(order),mats,T.init,row)
def kron(A,B,p):return [[a*b%p for a in ar for b in br] for ar in A for br in B]
def multiply_disjoint(A,B,p):
    assert not(set(A.order)&set(B.order))
    m=len(A.init);n=len(B.init)
    mats={i:tuple(kron(A.mats[i][b],eye(n),p) for b in (0,1)) for i in A.order}
    mats.update({i:tuple(kron(eye(m),B.mats[i][b],p) for b in (0,1)) for i in B.order})
    return Prog(A.order+B.order,mats,tuple(a*b%p for a in A.init for b in B.init),
                tuple(a*b%p for a in A.row for b in B.row))
def evals(B,w,p):return sum(T.eval(w,p) for T in B)%p
def grouped(terms,p):
    by={}
    for T,k in terms:
        if k%p:by.setdefault(T.order,[]).append((T,k))
    out=[]
    for xs in by.values():
        T=combine([x for x,k in xs],[k for x,k in xs],p)
        if T is not None:out.append(T)
    return out
def residual(B,X,Y,p):
    if not X:return B
    A=[[evals(B,x|y,p) for y in Y] for x in X]
    I=inverse(A,p)
    terms=[(T,1) for T in B]
    for j,y in enumerate(Y):
        for i,x in enumerate(X):
            if I[j][i]:
                for T in B:
                    L=remove_fixed(T,y,p)
                    for U in B:
                        R=remove_fixed(U,x,p)
                        terms.append((multiply_disjoint(L,R,p),-I[j][i]))
    return grouped(terms,p)
def basis(B,xvars,yvars,p,cap):
    X=[];Y=[];checks=0
    while True:
        R=residual(B,X,Y,p)
        W=witness(R,p,1) if R else None
        if W is None:return X,Y,checks
        assert len(X)<cap
        x={i:W[i] for i in xvars};y={i:W[i] for i in yvars}
        A=[[evals(B,a|b,p) for b in Y] for a in X]
        if X:
            I=inverse(A,p)
            b=[evals(B,x|a,p) for a in Y]
            c=[evals(B,a|y,p) for a in X]
            predicted=dot(mm([b],I,p)[0],c,p)
        else:predicted=0
        assert (evals(B,x|y,p)-predicted)%p==evals(R,x|y,p)!=0
        X.append(x);Y.append(y)
        inverse([[evals(B,a|b,p) for b in Y] for a in X],p)
        checks+=1

def mono(order,vars,p):
    return Prog(order,{i:([[1]],[[1]]) if i not in vars else ([[0]],[[1]]) for i in order},(1,),(1,))
def allwords(keys):
    return [dict(zip(keys,x)) for x in product((0,1),repeat=len(keys))]

# B(w,theta)= w_0 xor theta_0 for actual unique witness unit-CNF
# and literal designated first clause; candidates are constant-output
# legal search circuits. Source's two coordinates are actual bits.
cnt=0;actual=0
for n in (2,3):
    p=2;xvars=tuple(range(n));yvars=tuple(range(n,n*2))
    order=tuple(i for j in range(n) for i in (xvars[j],yvars[j]))
    B=[combine([mono(order,[0],p),mono(order,[n],p)],[1,1],p)]
    X,Y,k=basis(B,xvars,yvars,p,2)
    assert len(X)==len(Y)==2
    inv=inverse([[evals(B,a|b,p) for b in Y] for a in X],p)
    for x in allwords(xvars):
        w=[x[i] for i in xvars]
        F=bytes(Q.mark(Q.N.encode_formula(tuple(((i,w[i]),) for i in range(n)))))
        assert Q.val(F,bytes(Q.mark(w)))
        for y in allwords(yvars):
            theta=[y[i] for i in yvars]
            v=evals(B,x|y,p)
            assert v==int(w[0]!=theta[0])
            if v:assert not Q.val(F,bytes(Q.mark(theta)))
            # all rows reconstructed from actual chosen X via invertible sample.
            b=[evals(B,x|a,p) for a in Y]
            c=[evals(B,a|y,p) for a in X]
            assert v==dot(mm([b],inv,p)[0],c,p);cnt+=1
            actual+=1
    for y in allwords(yvars):assert any(evals(B,x|y,p)!=0 for x in X)
    print("unit family n",n,"actual pivot rows",X,"actual pivot columns",Y)
print("historical Val guarded actual relation/reconstruction checks",actual)
print("recursive mixed-order identity calls",scope["calls"],"dependency checks",scope["rels"])

# Actual truth-table-prefix omission for affine search/evaluation circuits.
# An n-bit full input's first 2^ell lex words have upper bits zero;
# the variable prefix coordinates are exactly ell low bits.
ell=2;p=2;xs=(0,1);ys=(2,3,4)
order=(2,0,3,1,4)
B=[combine([mono(order,[2],p),mono(order,[0,3],p),mono(order,[1,4],p)],[1,1,1],p)]
X,Y,k=basis(B,xs,ys,p,ell+1)
rows=allwords(xs);columns=allwords(ys)
G=[[evals(B,x|y,p) for y in Y] for x in rows]
z=next(z for z in product((0,1),repeat=len(rows)) if any(z) and all(dot(z,c,p)==0 for c in zip(*G)))
t=tuple(int(i==next(j for j,b in enumerate(z) if b)) for i in range(len(rows)))
assert dot(z,t,p)==1
ct=0
for y in columns:
    table=tuple(y[2]^ (y[3]&x[0]) ^ (y[4]&x[1]) for x in rows)
    assert tuple(evals(B,x|y,p) for x in rows)==table
    assert dot(z,table,p)==0 and table!=t
    ct+=1
print("actual affine truth-table-prefix omitted vector",t,"rank basis",k,"checked descriptions",ct)
print("all recursive mixed-order identity calls",scope["calls"],"dependency checks",scope["rels"])
