"""Finite field controls for the classical recurrence and sharp geometric application."""
from itertools import product
# flat prime field extension, brute irreducible monic for p^n small
def mod(poly,f,p):
    r=list(poly)
    while len(r)>=len(f):
        k=len(r)-len(f); a=r[-1]%p
        for j,c in enumerate(f):r[k+j]=(r[k+j]-a*c)%p
        while r and r[-1]==0:r.pop()
    return tuple(r+[0]*(len(f)-1-len(r)))
def mul(a,b,f,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return mod(c,f,p)
def power(a,k,f,p):
    r=(1,)+(0,)*(len(f)-2)
    while k:
        if k&1:r=mul(r,a,f,p)
        a=mul(a,a,f,p);k//=2
    return r
def trace(a,f,p):
    s=[0]*len(a)
    for _ in range(len(a)):
        s=[(x+y)%p for x,y in zip(s,a)];a=power(a,p,f,p)
    assert all(x==0 for x in s[1:])
    return s[0]
# irreducible f by brute divisor check for small n (separate direct finite tests)
def field(p,n):
    if n==1:return (0,1)
    for c in product(range(p),repeat=n):
        if not c[0]:continue
        f=c+(1,)
        ok=True
        for d in range(1,n//2+1):
            for g in product(range(p),repeat=d):
                if any(mod(f,g+(1,),p))==False:ok=False;break
            if not ok:break
        if ok:return f
    raise RuntimeError
cases=0; branches=0
for p,n,N in [(2,2,1),(2,4,2),(2,8,3),(3,3,1),(3,1,1),(5,1,1)]:
    f=field(p,n);els=list(product(range(p),repeat=n))
    one=(1,)+(0,)*(n-1);seq=[(one,)]
    for i in range(N):
        new=[]
        for path in seq:
            z=path[-1]
            for x in els:
                if not any(x):continue
                lhs=power(x,p,f,p); rhs=mul(power(z,p-1,f,p),x,f,p)
                rhs=tuple((r+s)%p for r,s in zip(rhs,one))
                if lhs==rhs:new.append(path+(x,))
        seq=new
    exp=p**N if n%(p**N)==0 else 0
    assert len(seq)==exp,(p,n,N,len(seq),exp)
    for path in seq:
        x=path[-1]; degree=next(d for d in range(1,n+1) if power(x,p**d,f,p)==x) if p==2 else None
        orbit=[]; y=path
        while y not in orbit:
            orbit.append(y); y=tuple(power(z,p,f,p) for z in y)
        assert len(orbit)==p**N
        if degree is not None:assert degree==p**N
        if n==p**N:
            assert trace(power(x,p-1,f,p),f,p)!=0 and trace(power(x,p**n-2,f,p),f,p)!=0
        branches+=1
    cases+=1
print('PASS prime/extension family controls='+str(cases)+'; genuine checked point/Frobenius orbit branches='+str(branches))
