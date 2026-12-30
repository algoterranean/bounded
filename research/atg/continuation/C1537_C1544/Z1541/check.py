from itertools import product
from random import Random
from fractions import Fraction as Q
rng=Random(1541)

# Strict two-site instance of the envelope algebra (not new geometry):
theta=Q(3,4); beta=2; m=16
delta=2*theta**beta-(1+theta**m)
assert delta>0 and 2*theta**12<delta and 6**beta>13

def vp(x,p,h):
    k=0
    while k<h and x%p==0:
        x//=p;k+=1
    return k

def generators(cols,d,p,h):
    M=p**h
    if not cols:return []
    A=[[c[i]%M for c in cols] for i in range(d)]
    C=[row.copy() for row in A] # original coordinates, same column ops
    n=len(cols);k=0
    while k<min(d,n):
        opts=[(vp(A[i][j],p,h),i,j) for i in range(k,d) for j in range(k,n) if A[i][j]%M]
        if not opts:break
        e,i,j=min(opts);s=p**e
        A[k],A[i]=A[i],A[k]
        for row in A+C:row[k],row[j]=row[j],row[k]
        unit=A[k][k]//s
        inv=pow(unit,-1,M)
        A[k]=[x*inv%M for x in A[k]]
        assert A[k][k]==s
        for j in range(k+1,n):
            assert A[k][j]%s==0
            f=A[k][j]//s
            for mat in (A,C):
                for i in range(d):mat[i][j]=(mat[i][j]-f*mat[i][k])%M
        for i in range(k+1,d):
            assert A[i][k]%s==0
            f=A[i][k]//s
            A[i]=[(x-f*y)%M for x,y in zip(A[i],A[k])]
        k+=1
    for j in range(k,n):assert all(C[i][j]==0 for i in range(d))
    return [tuple(C[i][j] for i in range(d)) for j in range(k)]

def span(cols,d,M):
    states={(0,)*d}
    for c in cols:
        states={tuple((x_i+t*c_i)%M for x_i,c_i in zip(x,c)) for x in states for t in range(M)}
    return states
modcontrols=0
for p,h in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    M=p**h
    for _ in range(60):
        d=rng.randrange(1,4);n=rng.randrange(1,5)
        cols=[tuple(rng.randrange(M) for _ in range(d)) for _ in range(n)]
        G=generators(cols,d,p,h)
        assert len(G)<=d and span(cols,d,M)==span(G,d,M)
        modcontrols+=1

def mv(A,g,M):return tuple(sum(x*y for x,y in zip(row,g))%M for row in A)
def vx(v,A,M):return tuple(sum(v[i]*A[i][j] for i in range(len(v)))%M for j in range(len(A[0])))
def dot(v,c,M):return sum(x*y for x,y in zip(v,c))%M
def tt(a,T,c,bits,M):
    v=a
    for g,e in zip(T,bits):v=vx(v,g[e],M)
    return dot(v,c,M)
def sumM(A):
    return [[sum(M[i][j] for M in A) for j in range(len(A[0][0]))] for i in range(len(A[0]))]
def detect(a,T,c,p,h):
    M=p**h
    suff=[None]*(len(T)+1);suff[-1]=[] if not any(c) else [tuple(c)]
    for i in range(len(T)-1,-1,-1):
        suff[i]=generators([mv(A,g,M) for A in T[i] for g in suff[i+1]],len(T[i][0]),p,h)
    if not any(dot(a,g,M) for g in suff[0]):return None
    v=a;word=[]
    for i,G in enumerate(T):
        e=next(e for e,A in enumerate(G) if any(dot(vx(v,A,M),g,M) for g in suff[i+1]))
        word.append(e);v=vx(v,G[e],M)
    assert dot(v,c,M)!=0
    return word
detectcontrols=0;decodes=0;residuedecodes=0
for p,h in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    M=p**h
    for _ in range(40):
        d=rng.randrange(1,5);n=rng.randrange(1,7)
        T=[[[[rng.randrange(M) for j in range(d)] for i in range(d)] for e in range(2)] for i in range(n)]
        a=[rng.randrange(M) for i in range(d)];c=[rng.randrange(M) for i in range(d)]
        possible=[w for w in product(range(2),repeat=n) if tt(a,T,c,w,M)]
        found=detect(a,T,c,p,h)
        assert bool(possible)==(found is not None)
        if found is not None: assert tt(a,T,c,found,M);decodes+=1
        detectcontrols+=1
        # Shared-coordinate detection after summing every other bit.
        types=['z' if i%2==0 else 'b' for i in range(n)]
        C=[G if x=='z' else [sumM(G)] for x,G in zip(types,T)]
        zword=detect(a,C,c,p,h)
        if zword is not None:
            P=[ [G[e]] if typ=='z' else G for typ,G,e in zip(types,T,zword)]
            # Conditional sums identify a b with nonzero actual coefficient.
            pref=[]
            for G in P:
                Y=[]
                for e in range(len(G)):
                    gs=P[:]
                    for i,old in enumerate(pref):gs[i]=[P[i][old]]
                    gs[len(pref)]=[G[e]]
                    Y.append(tt(a,[[sumM(K)] for K in gs],c,[0]*n,M))
                pref.append(next(e for e,x in enumerate(Y) if x))
            bits=[zword[i] if types[i]=='z' else pref[i] for i in range(n)]
            assert tt(a,T,c,bits,M)
            residuedecodes+=1

# Sparse source polynomial basis synthesis for a genuinely source-driven
# finite comparison automaton with parity, OR and product registers.
def mons(d,D):return [a for a in product(range(D+1),repeat=d) if sum(a)<=D]
def constant(d,c):return {(0,)*d:c} if c else {}
def variable(d,i):return {tuple(int(j==i) for j in range(d)):1}
def add(P,Q):
    R=P.copy()
    for a,v in Q.items():R[a]=R.get(a,0)+v
    return {a:v for a,v in R.items() if v}
def mul(P,Q):
    R={}
    for a,v in P.items():
        for b,w in Q.items():
            c=tuple(i+j for i,j in zip(a,b));R[c]=R.get(c,0)+v*w
    return {a:v for a,v in R.items() if v}
def scale(P,k):return {a:k*v for a,v in P.items() if k*v}
def mpow(P,n,d):
    R=constant(d,1)
    for _ in range(n):R=mul(R,P)
    return R
def degree(P):return max((sum(a) for a in P),default=0)
def ev(P,r):return sum(v*__import__('math').prod(x**k for x,k in zip(r,a)) for a,v in P.items())
def feature(r,ms,M):return [__import__('math').prod(x**k for x,k in zip(r,a))%M for a in ms]

def synth(layers,term,d,M):
    # layers: per-bit list of edges (v,u,mask,updates), deterministic
    demand=[None]*(len(layers)+1);demand[-1]={v:degree(H) for v,H in term.items()}
    for i in range(len(layers)-1,-1,-1):
        out={}
        for edges in layers[i]:
            for v,u,P,L in edges:
                out[v]=max(out.get(v,0),degree(P)+max(map(degree,L))*demand[i+1][u])
        demand[i]=out
    bases=[[(v,a) for v,D in sorted(degs.items()) for a in mons(d,D)] for degs in demand]
    T=[]
    for i,opts in enumerate(layers):
        rows={a:j for j,a in enumerate(bases[i])};cols={a:j for j,a in enumerate(bases[i+1])}
        mats=[]
        for edges in opts:
            A=[[0]*len(cols) for _ in rows]
            for v,u,P,L in edges:
                for target,j in cols.items():
                    uu,alpha=target
                    if uu!=u:continue
                    Q=P
                    for poly,k in zip(L,alpha):Q=mul(Q,mpow(poly,k,d))
                    for beta,c in Q.items():
                        A[rows[v,beta]][j]=(A[rows[v,beta]][j]+c)%M
            mats.append(A)
        T.append(mats)
    a=[int(v==0)*feature((0,0),[alpha],M)[0] for v,alpha in bases[0]]
    c=[term[v].get(alpha,0)%M for v,alpha in bases[-1]]
    return a,T,c

synthcontrols=0
for M in (2,4,8,9):
    for n in range(2,7):
        d=2;x,y=[variable(d,i) for i in range(d)]
        one=constant(d,1)
        layers=[]
        # Actual parity of first group and OR of second group.
        for i in range(n):
            opts=[]
            for e in range(2):
                ux=add(constant(d,e),scale(x,1-2*e)) if i%2==0 else x
                uy=add(constant(d,e),scale(y,1-e)) if i%2 else y
                opts.append([(0,0,one,[ux,uy])])
            layers.append(opts)
        # True actual branch on parity, singleton input. Nonlinear update
        # y:=x*y on selected branch, other branch receives zero readout.
        layers.append([[(0,1,x,[x,mul(x,y)]),(0,2,add(one,scale(x,-1)),[x,y])]])
        term={1:add(constant(d,3),y),2:{}}
        a,T,c=synth(layers,term,d,M)
        for bits in product(range(2),repeat=n):
            parity=sum(bits[::2])%2;orr=int(any(bits[1::2]))
            expected=0 if not parity else 3+orr
            assert tt(a,T,c,tuple(bits)+(0,),M)==expected%M
            synthcontrols+=1
print(f"PASS strict envelope slack; {modcontrols} exact residue-module spans; {detectcontrols} detector controls; {decodes} nonzero-word decodes; {residuedecodes} shared-coordinate residue decodes; {synthcontrols} actual affine/branch feature synthesis words")
