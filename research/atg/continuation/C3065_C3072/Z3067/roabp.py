"""Explicit F3 same-order linear IPS checker on historical raw formulas.
Dense univariate coefficients and all matrix entries physically paid.
One-split mixed packet with exact native Resolution record branch.
"""
from pathlib import Path
from itertools import product,permutations
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2537_C2544/R2537'),str(R/'C2001_C2008/G2004'),str(R/'C3057_C3064/Z3059')]
import native_prefix as P
import packed_q as Q
import lift as L
N=Q.N
# Exact old ConePack framing: length-prefix plus tail marker.
def enc(ws):
    z=(1,)
    for w in reversed(ws):z=(1,)*len(w)+(0,)+tuple(w)+z+(1,)
    return z
def dec(w):
    out=[]
    while w!=(1,):
        assert w and w[-1]==1
        t=w[:-1];k=t.index(0);assert all(v==1 for v in t[:k])
        t=t[k+1:];assert k<=len(t);out.append(t[:k]);w=t[k:]
    return out
def nat(x):return tuple((x>>i)&1 for i in range(x.bit_length()))
def num(w):
    a=sum(x<<i for i,x in enumerate(w));assert nat(a)==w
    return a
def f3(v):
    assert v in (0,1,2)
    return (v&1,v>>1)
def poly(w):
    assert w and len(w)%2==0
    a=[w[i]+2*w[i+1] for i in range(0,len(w),2)]
    assert max(a)<3
    return a
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%3
    return r
def pscale(v,a):return [(v*x)%3 for x in a]
def packet(order,Q):
    # Q: coefficient ABP list; layer matrix[row][column]=dense poly.
    return enc([enc([nat(v) for v in order]),enc([enc([enc([enc([tuple(z for c in p for z in f3(c)) for p in row]) for row in M]) for M in A]) for A in Q])])
def unpack(w):
    assert all(v in (0,1) for v in w)
    a,b=dec(w);order=list(map(num,dec(a)))
    Q=[[[[poly(p) for p in dec(row)] for row in dec(M)] for M in dec(A)] for A in dec(b)]
    return order,Q
def raw(F):
    return P.raw([[(abs(l)-1,l>0) for l in sorted(c)] for c in F])
def norm(F):
    return [c for c in F if not any(-l in c for l in c)]
def factors(F,n):
    return [{abs(l):[1,2] if l>0 else [0,1] for l in c} for c in norm(F)]+[{j:[0,2,1]} for j in range(1,n+1)]
def basis(rows,d):
    B={}
    for r in rows:
        r=list(r)
        for j in sorted(B):
            z=r[j]
            if z:r=[(a-z*b)%3 for a,b in zip(r,B[j])]
        if any(r):
            j=next(j for j in range(d) if r[j]);B[j]=[(pow(r[j],-1,3)*v)%3 for v in r]
    return list(B.values())
def check(f,w):
    try:
        F=P.parse_raw(f);n=max((abs(l) for c in F for l in c),default=0)
        order,A=unpack(tuple(w));assert sorted(order)==list(range(1,n+1))
        ps=factors(F,n);assert len(A)==len(ps)
        if n==0:
            # fixed zero-variable format: a single 1x1 constant matrix per coefficient.
            assert all(len(a)==1 and len(a[0])==1 and len(a[0][0])==1 and len(a[0][0][0])==1 for a in A)
            return sum(a[0][0][0][0] for a in A)%3==1
        dims=[1]*len(A)
        B=[[1]*(len(A)+1)] # +constant minus1 block, value2 carried at terminal
        for j,v in enumerate(order):
            M=[];new=[]
            for a,p,d in zip(A,ps,dims):
                assert len(a)==n
                R=a[j];assert len(R)==d and d>0 and R[0]
                c=len(R[0]);assert all(len(row)==c for row in R)
                new.append(c)
                M.append([[pmul(z,p.get(v,[1])) for z in row] for row in R])
            degree=max([1]+[len(z) for a in M for row in a for z in row])
            def step(r,k):
                out=[];off=0
                for a,p,d in zip(M,new,dims):
                    out.extend(sum(r[off+i]*(a[i][j][k] if k<len(a[i][j]) else 0) for i in range(d))%3 for j in range(p))
                    off+=d
                out.append(r[-1] if k==0 else 0)
                return out
            B=basis((step(r,k) for r in B for k in range(degree)),sum(new)+1);dims=new
        assert all(d==1 for d in dims)
        return all((sum(r[:-1])+2*r[-1])%3==0 for r in B)
    except (AssertionError,ValueError,IndexError,TypeError):return False
def width1(order,coeff):
    out=[]
    for p in coeff:
        out.append([[[p.get(v,[1])]] for v in order])
    return out
def tseitin(edges,charge):
    n=len(edges);V=len(charge);F=[];coef=[]
    pref={};ae=[1,1] # 1−2x mod3 =1+x
    for v,c in enumerate(charge):
        js=[j+1 for j,e in enumerate(edges) if v in e]
        cv=1 if c==0 else 2
        after=pow(2,sum(charge[v+1:]),3)
        for a in product([0,1],repeat=len(js)):
            if sum(a)%2==c:continue
            C=frozenset(-j if z else j for j,z in zip(js,a));F.append(C)
            # local coefficient (w(a)-c_v)*later charges /2 mod3
            scalar=(pow(2,sum(a),3)-cv)*after*2%3
            q=dict(pref);q[1]=pscale(scalar,q.get(1,[1]));coef.append(q)
        for j in js:pref[j]=pmul(pref.get(j,[1]),ae)
    pre={}
    for j in range(1,n+1):
        # -4/2=1 mod3, prefix edge squares
        coef.append(dict(pre))
        pre[j]=pmul(ae,ae)
    return F,coef
def duplicate4(A):
    # Four identical paths sum to the same coefficient in F3.
    assert len(A)>=2 and all(len(m)==len(m[0])==1 for m in A)
    p=[M[0][0] for M in A]
    return [[[p[0] for _ in range(4)]]]+[[[z if i==j else [0] for j in range(4)] for i in range(4)] for z in p[1:-1]]+[[[p[-1]] for _ in range(4)]]
checks=tamper=points=0;maxwire=0
for edges,charges in [
    ([(0,1),(1,2),(2,0)],[1,0,0]),
    ([(0,1),(1,2),(2,3),(3,0),(0,2)],[1,1,1,0]),
    ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],[1,0,0,0])]:
    G,coef=tseitin(edges,charges);g=raw(G);n=len(edges)
    assert all(not N.raw_verify(g[:-1],w) for w in product([0,1],repeat=n))
    for order in (list(range(1,n+1)),list(range(n,0,-1)),list(range(2,n+1))+[1]):
        A=width1(order,coef);w=packet(order,A);assert check(g,w)
        A[0]=duplicate4(A[0]);w4=packet(order,A);assert check(g,w4)
        # erase one genuine nonzero coefficient => invalid formal identity.
        A[0]=[[[[0]]]]+[[[[1]]]]*(n-1);assert not check(g,packet(order,A))
        assert not check(g,w[:-1]);checks+=2;tamper+=2;maxwire=max(maxwire,len(w4))
        def ev(p,x):return sum(c*pow(x,k,3) for k,c in enumerate(p))%3
        for a in product(range(3),repeat=n):
            val=0
            for q,p in zip(coef,factors(G,n)):
                u=1
                for j,x in enumerate(a,1):u=u*ev(q.get(j,[1]),x)*ev(p.get(j,[1]),x)%3
                val=(val+u)%3
            assert val==1;points+=1
# Literal mixed formula, one physical split, canonical compact renumbering of each branch.
F=L.H;f=L.raw;pi=L.er
G,coef=tseitin([(0,1),(1,2),(2,0)],[1,0,0]);g=raw(G);rho=packet([1,2,3],width1([1,2,3],coef))
k=max(abs(l) for c in F for l in c);s=k+4
shift=lambda l:(1 if l>0 else -1)*(abs(l)+k)
H=[c|{-s} for c in F]+[frozenset([s]+[shift(l) for l in c]) for c in G]
h=raw(H)
def branch(h,s,b):
    F=P.parse_raw(h);C=[c-{(-s if b else s)} for c in F if (s if b else -s) not in c]
    vs=sorted(set(abs(l) for c in C for l in c));rename={v:i+1 for i,v in enumerate(vs)}
    return raw([frozenset((1 if l>0 else -1)*rename[abs(l)] for l in c) for c in C])
def pure_resolution(f,w):
    try:
        D=P.Decode(list(w));n=D.nat()
        for _ in range(n):
            tag=D.nat()
            if tag==2:D.nat();D.nat();D.lit();D.clause()
            elif tag==3:D.nat();D.clause()
            else:return False
        D.nat();assert D.done()
        return P.check_er_native(f,bytes(w))
    except (AssertionError,IndexError,ValueError,TypeError):return False
def mixcheck(h,w):
    try:
        a,b,c=dec(tuple(w));s=num(a)
        assert s>0 and any(s in c or -s in c for c in P.parse_raw(h))
        return pure_resolution(branch(h,s,True),b) and check(branch(h,s,False),c)
    except (AssertionError,IndexError,ValueError,TypeError):return False
assert branch(h,s,True)==f and branch(h,s,False)==g
mix=enc([nat(s),tuple(pi),rho]);assert mixcheck(h,mix)
assert not mixcheck(h,mix[:-1])
assert not mixcheck(h,enc([nat(s-1),tuple(pi),rho]))
print('F3 actual same-order IPS packets',checks,'tamper rejects',tamper,'extensionless field point identities',points,'max packet bits',maxwire,
      'mixed raw bits',len(h),'mixed cert bits',len(mix),'two exact native branch restrictions, two mixed tamper rejects')
