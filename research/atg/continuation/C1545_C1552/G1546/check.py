from itertools import product
from math import comb
import random
rng=random.Random(1546)
def B(a,x):
    z=1
    for ai,xi in zip(a,x): z*=comb(xi,ai) if xi>=ai else 0
    return z
def w(a,K,p): return max(0,(sum(a)-K+p-2)//(p-1))
def aff(A,b,x,p): return tuple((c+sum(ai*xi for ai,xi in zip(row,x)))%p for row,c in zip(A,b))
def coeff(f,beta,p,h):
    q=p**h
    c=0
    for t in product(*(range(i+1) for i in beta)):
        c+=(-1)**(sum(beta)-sum(t))*B(t,beta)*f(t)
    return c%q
closure=exact=prodcheck=0
for p,h,d in [(2,1,4),(2,3,4),(2,4,5),(3,2,3),(3,3,3),(5,2,2)]:
    q=p**h
    alphas=list(product(range(p),repeat=d))
    for _ in range(13):
        K=rng.randrange(4)
        A=[[rng.randrange(p) for j in range(d)] for i in range(d)]
        b=[rng.randrange(p) for i in range(d)]
        a=rng.choice(alphas)
        def g(x):return p**w(a,K,p)*B(a,x)%q
        f=lambda x:g(aff(A,b,x,p))
        cs={beta:coeff(f,beta,p,h) for beta in alphas}
        for beta,c in cs.items():
            assert c%min(p**w(beta,K,p),q)==0
            closure+=1
            if w(beta,K,p)<h: assert (c//p**w(beta,K,p))*p**w(beta,K,p)==c
        for x in alphas:
            assert sum(c*B(beta,x) for beta,c in cs.items())%q==f(x)
            exact+=1
        J=rng.randrange(3); z=rng.choice(alphas)
        fprod=lambda x:g(x)*p**w(z,J,p)*B(z,x)%q
        for beta in alphas:
            assert coeff(fprod,beta,p,h)%min(p**w(beta,K+J,p),q)==0
            prodcheck+=1
# Moving control quotient: explicitly enumerate target row-space basis via finite-field elimination.
def basis(rows,p,d):
    B=[]
    for row in rows:
        v=list(row)
        for j,b in B:
            c=v[j]
            v=[(a-c*y)%p for a,y in zip(v,b)]
        if any(v):
            j=next(i for i,x in enumerate(v) if x)
            c=pow(v[j],-1,p)
            B.append((j,[(a*c)%p for a in v]))
    return [v for j,v in B]
def mul(row,A,p):return tuple(sum(c*ar[i] for c,ar in zip(row,A))%p for i in range(len(A[0])))
quotient=charcheck=0
for _ in range(12):
    d=5; p=2; n=4
    As=[[[rng.randrange(2) for _ in range(d)] for _ in range(d)] for _ in range(n)]
    bs=[[rng.randrange(2) for _ in range(d)] for _ in range(n)]
    obs=[[rng.randrange(2) for _ in range(d)] for _ in range(n)]
    U=[None]*(n+1);U[n]=[]
    for i in range(n-1,-1,-1):U[i]=basis([obs[i]]+[mul(a,As[i],p) for a in U[i+1]],2,d)
    for i in range(n):
        lookup={}
        for x in product(range(2),repeat=d):
            s=aff(U[i],[0]*len(U[i]),x,2)
            y=aff(As[i],bs[i],x,2)
            vals=(aff([obs[i]],[0],x,2),aff(U[i+1],[0]*len(U[i+1]),y,2))
            assert s not in lookup or lookup[s]==vals
            lookup[s]=vals; quotient+=1
            a=tuple(rng.randrange(2) for _ in range(d))
            c=lambda af,xx:(-1)**sum(ai*xi for ai,xi in zip(af,xx))
            assert c(a,y)==c(a,bs[i])*c(mul(a,As[i],2),x)
            charcheck+=1
print(f"weighted coefficient divisibility {closure}; exact Newton transfer values {exact}; product filtration {prodcheck}; moving quotient {quotient}; binary character pullback {charcheck}")
