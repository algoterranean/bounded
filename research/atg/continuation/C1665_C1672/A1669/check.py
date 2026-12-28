from itertools import product
from random import Random
rng=Random(1669)
def litval(l,w):return w[abs(l)-1]==int(l>0)
def val(F,w):return all(any(litval(l,w)for l in C)for C in F)
def bank(G,n):
    m=len(G);zs=[n+i+1 for i in range(m)];A=[];B=[];cp=[];ds=[];es={}
    for j,C in enumerate(G):
        bypass=[zs[i]for i in range(m)if i!=j]
        cp.append(len(A));A.append(frozenset(list(C)+bypass))
        w=[0]*(n+m);w[zs[j]-1]=1
        for l in C:w[abs(l)-1]=int(l<0)
        B.append(tuple(w))
        dd=[]
        for l in C:
            dd.append(len(A));A.append(frozenset([-zs[j],-l]+bypass))
            q=w[:];q[abs(l)-1]=int(l>0);B.append(tuple(q))
        ds.append(dd)
    for i in range(m):
        for j in range(i+1,m):
            es[i,j]=es[j,i]=len(A);A.append(frozenset((-zs[i],-zs[j])))
            w=[0]*(n+m);w[zs[i]-1]=w[zs[j]-1]=1;B.append(tuple(w))
    return A,B,zs,cp,ds,es
class Proof:
    def __init__(self,base):self.base=list(base);self.cs=list(base);self.ops=[('ax',i)for i in range(len(base))]
    def res(self,i,j,p):
        assert p in self.cs[i] and -p in self.cs[j]
        C=(self.cs[i]-{p})|(self.cs[j]-{-p})
        self.cs.append(C);self.ops.append(('res',i,j,p));return len(self.cs)-1
    def weak(self,i,C):
        C=frozenset(C);assert self.cs[i]<=C
        self.cs.append(C);self.ops.append(('weak',i,C));return len(self.cs)-1
def exhaustive(G,n):
    P=Proof(G);block={}
    for w in product((0,1),repeat=n):
        i=next(i for i,C in enumerate(G)if not any(litval(l,w)for l in C))
        C=frozenset(-j if b else j for j,b in enumerate(w,1))
        block[w]=P.weak(i,C)
    for k in range(n,0,-1):
        block={v:P.res(block[v+(0,)],block[v+(1,)],k)for v in product((0,1),repeat=k-1)}
    assert P.cs[block[()]]==frozenset()
    return P
def lift(G,A,zs,cp,ds,es,P):
    Q=Proof(A);units=[];m=len(G)
    for j,C in enumerate(G):
        zz=zs[j];q=cp[j];dd=list(ds[j])
        for i,zi in enumerate(zs):
            if i==j:continue
            q=Q.res(q,es[i,j],zi);dd=[Q.res(d,es[i,j],zi)for d in dd]
        for l,d in zip(C,dd):q=Q.res(q,d,l)
        if Q.cs[q]==frozenset():return Q
        assert Q.cs[q]==frozenset((-zz,));units.append(q)
    mp={}
    for j,C in enumerate(G):
        q=cp[j]
        for i,zi in enumerate(zs):
            if i!=j:q=Q.res(q,units[i],zi)
        assert Q.cs[q]==C;mp[j]=q
    for i,op in enumerate(P.ops[len(G):],len(G)):
        if op[0]=='weak':q=Q.weak(mp[op[1]],op[2])
        else:q=Q.res(mp[op[1]],mp[op[2]],op[3])
        mp[i]=q
    assert Q.cs[-1]==frozenset();return Q
def restrict(Q,G,zs):
    S=set(zs);P=Proof(G);mp={}
    def r(C):
        if any(-z in C for z in S):return None
        return C-S
    for i,(C,op) in enumerate(zip(Q.cs,Q.ops)):
        D=r(C)
        if D is None:continue
        if op[0]=='ax':mp[i]=G.index(D)
        elif op[0]=='weak':mp[i]=P.weak(mp[op[1]],D)
        else:
            _,a,b,p=op
            if abs(p) in S:
                j=b if p<0 else a # parent with positive assigned-false literal
                assert j in mp;mp[i]=P.weak(mp[j],D)
            else:
                mp[i]=P.res(mp[a],mp[b],p);assert P.cs[mp[i]]==D
    assert P.cs[mp[len(Q.cs)-1]]==frozenset();return P
bankchecks=lifts=restrictions=steps=0
for _ in range(120):
    n=rng.randrange(1,5)
    # unique non-taut clauses, force contradiction via actual unit pair
    G=[frozenset((1,)),frozenset((-1,))]
    for _ in range(rng.randrange(5)):
        js=rng.sample(range(1,n+1),rng.randrange(1,n+1))
        G.append(frozenset(j if rng.randrange(2) else -j for j in js))
    G=list(dict.fromkeys(G))
    A,B,zs,cp,ds,es=bank(G,n)
    for i,w in enumerate(B):
        assert [j for j,C in enumerate(A)if not any(litval(l,w)for l in C)]==[i]
        bankchecks+=1
    P=exhaustive(G,n);Q=lift(G,A,zs,cp,ds,es,P);lifts+=1
    R=restrict(Q,G,zs);restrictions+=1
    steps+=len(Q.ops)+len(R.ops)-len(Q.base)-len(R.base)
print('exact bank rows',bankchecks,'G-to-H derivations',lifts,'H-to-G restricted proofs',restrictions,'checked weakening/resolution lines',steps)
