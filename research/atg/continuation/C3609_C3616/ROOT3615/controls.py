"""Native sparse PC / NS field-descent controls, not proof-system lower-bound tests."""
from random import Random
R=Random(3615)
Z=(0,0); X=(1,0); Y=(0,1)
def add(*ps):
    q={}
    for p in ps:
        for m,a in p.items():
            q[m]=q.get(m,0)^a
            if not q[m]: del q[m]
    return q
def mul(a,b,mod):
    z=0; d=mod.bit_length()-1
    while b:
        if b&1: z^=a
        b>>=1; a<<=1
        if a>>d: a^=mod
    return z
def scale(a,p,mod):
    return {m:mul(a,b,mod) for m,b in p.items() if a and b}
def times(p,q,mod):
    return add(*({(m[0]+n[0],m[1]+n[1]):mul(a,b,mod)} for m,a in p.items() for n,b in q.items()))
def shift(p,x):
    return {(m[0]+(x==0),m[1]+(x==1)):a for m,a in p.items()}
def irred(mod):
    e=mod.bit_length()-1
    for d in range(1,e//2+1):
        for f in range(1<<d,1<<(d+1)):
            q=mod
            while q and q.bit_length()>=f.bit_length():
                q^=f<<(q.bit_length()-f.bit_length())
            if not q: return False
    return True
def check(proof,A,mod):
    for i,(p,kind,args) in enumerate(proof):
        if kind=='ax':
            assert p==A[args[0]]
        elif kind=='lin':
            j,k,a,b=args; assert max(j,k)<i
            assert p==add(scale(a,proof[j][0],mod),scale(b,proof[k][0],mod))
        else:
            j,x=args; assert j<i and p==shift(proof[j][0],x)
def make(A,mod):
    e=mod.bit_length()-1; sz=1<<e
    P=[(p,'ax',(j,)) for j,p in enumerate(A)]
    def l(j,k,a,b):
        P.append((add(scale(a,P[j][0],mod),scale(b,P[k][0],mod)),'lin',(j,k,a,b)))
        return len(P)-1
    def v(j,x):
        P.append((shift(P[j][0],x),'var',(j,x)))
    for _ in range(8):
        j=R.randrange(len(P)); k=R.randrange(len(P))
        l(j,k,R.randrange(sz),R.randrange(sz)); v(len(P)-1,R.randrange(2))
    while True:
        a,b,c,d=[R.randrange(sz) for _ in range(4)]
        det=mul(a,d,mod)^mul(b,c,mod)
        if det: break
    j=l(0,1,a,b); k=l(0,1,c,d)
    inv=next(i for i in range(1,sz) if mul(i,det,mod)==1)
    l(j,k,mul(inv,d^c,mod),mul(inv,a^b,mod))
    assert P[-1][0]=={Z:1}
    check(P,A,mod)
    return P
def descent(P,A,mod):
    # Finite coefficient-span basis with 1 first; extend to coordinate functionals.
    e=mod.bit_length()-1
    piv={}; basis=[]
    def reduce(a):
        mask=0
        while a:
            h=a.bit_length()-1
            if h not in piv: break
            u,m=piv[h];a^=u;mask^=m
        return a,mask
    def insert(a):
        v,m=reduce(a)
        if not v:return
        piv[v.bit_length()-1]=(v,m^(1<<len(basis)));basis.append(a)
    insert(1)
    for p,_,_ in P:
        for a in p.values(): insert(a)
    r=len(basis)
    for i in range(e): insert(1<<i)
    assert len(basis)==e
    def coord(a):
        v,m=reduce(a); assert v==0;return m
    def project(p,i):
        return {m:1 for m,a in p.items() if coord(a)>>i&1}
    B=[]; refs=[]
    for j,a in enumerate(A):B.append((a,'ax',(j,)))
    B.append(({},'lin',(0,0,0,0)));zero=len(B)-1
    def plus(j,k):
        B.append((add(B[j][0],B[k][0]),'lin',(j,k,1,1)));return len(B)-1
    for p,kind,args in P:
        line=[]
        for i in range(r):
            if kind=='ax':
                k=args[0] if i==0 else zero
            elif kind=='var':
                j,x=args;src=refs[j][i]
                B.append((shift(B[src][0],x),'var',(src,x)));k=len(B)-1
            else:
                j,k,a,b=args;terms=[]
                for c,h in enumerate(basis[:r]):
                    if coord(mul(a,h,mod))>>i&1:terms.append(refs[j][c])
                    if coord(mul(b,h,mod))>>i&1:terms.append(refs[k][c])
                k=zero
                for t in terms:k=plus(k,t)
            assert B[k][0]==project(p,i)
            assert set(B[k][0])<=set(p)
            line.append(k)
        refs.append(line)
    assert B[refs[-1][0]][0]=={Z:1}
    B=B[:refs[-1][0]+1] # last required line is the first coordinate of the last original line
    check(B,A,3)
    assert B[-1][0]=={Z:1}
    return r,len(B),sum(len(x[0]) for x in B),len(P)*r
A=[{X:1,Z:1},{X:1},{Y:1,(0,2):1}]
cases=lines=monos=coordinates=ns=0
for mod in [3,7,11,19,37,131,283,4179,65581]:
    assert irred(mod),hex(mod)
    e=mod.bit_length()-1
    for trial in range(8):
        P=make(A,mod);r,n,s,c=descent(P,A,mod)
        cases+=1;lines+=n;monos+=s;coordinates+=c
        a=R.randrange(1<<e)
        p=add({Z:1},scale(a,A[1],mod));q=add({Z:1},scale(a,A[0],mod))
        assert add(times(p,A[0],mod),times(q,A[1],mod))=={Z:1}
        p0={m:1 for m,v in p.items() if v&1}; q0={m:1 for m,v in q.items() if v&1}
        assert add(times(p0,A[0],3),times(q0,A[1],3))=={Z:1}
        assert set(p0)<=set(p) and set(q0)<=set(q)
        ns+=1
    print('extension degree',e,'last span rank',r)
# Domain-change counterexample: root of a^2+a+1=0 in GF4, not a Boolean point.
a=2; assert mul(a,a,7)^a^1==0 and mul(a,a,7)^a!=0
assert mul(mul(a,a,7),mul(a,a,7),7)^a==0
print('PC cases',cases,'base lines',lines,'base monomials',monos,'coordinate tests',coordinates,'NS cases',ns,'domain change 1')
