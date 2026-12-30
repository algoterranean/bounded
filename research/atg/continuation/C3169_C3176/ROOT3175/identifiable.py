"""Exact Frobenius test with supplied W4 and paid Kruskal rank lower bounds.
Construct fully concise defect-one tensors with explicit conjugate pairs."""
from itertools import product,combinations
from pathlib import Path
from functools import reduce
from random import Random
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3161_C3168/ROOT3167'))
from extension import rr4
from centroid import concise,conj_tensor,random_inv
import powers as PW
import ns3148 as NS
mul=PW.mul4
xor=lambda a:reduce(int.__xor__,a,0)
def inv4(x):return next(y for y in (1,2,3)if mul(x,y)==1)
def prod4(xs):return reduce(mul,xs,1)
def cp_array(W,d): 
    assert all(len(w)==sum(d)for w in W)
    a,b,c=d
    return tuple(xor(mul(mul(w[i],w[a+j]),w[a+b+h])for w in W)
                 for i,j,h in product(range(a),range(b),range(c)))
def normalize(w,d):
    a,b,c=d
    u,v,z=w[:a],w[a:a+b],w[a+b:]
    if not any(u)or not any(v)or not any(z):return None
    s=next(x for x in u if x);t=next(x for x in v if x)
    return tuple(mul(x,inv4(s))for x in u)+tuple(mul(x,inv4(t))for x in v)+tuple(mul(mul(s,t),x)for x in z)
def square(w):return tuple(mul(x,x)for x in w)
def rank4rows(A,m):return len(rr4(A,m)[1])
def certified_k(W,d,lower,cap):
    """All omitted-column subsets of bounded size explicitly checked;
    cap is a fixed exterior parameter, not unbounded input work."""
    k=len(W);off=0;checks=0
    for dim,r in zip(d,lower):
        if not (1<=r<=dim and 0<=k-r<=cap):return False,checks
        for omitted in combinations(range(k),k-r):
            I=[j for j in range(k)if j not in omitted]
            A=[tuple(W[j][off+i]for j in I)for i in range(dim)]
            if rank4rows(A,r)!=r:return False,checks
            checks+=1
        off+=dim
    return sum(lower)>=2*k+2,checks
def decide_identifiable(T,d,W,lower,cap=1):
    if not W or any(v not in (0,1)for v in T)or len(T)!=d[0]*d[1]*d[2] or any(len(x)!=sum(d)for x in W):return 'guard',None,0
    if any(v not in (0,1,2,3)for w in W for v in w)or cp_array(W,d)!=tuple(T):return 'guard',None,0
    ok,checks=certified_k(W,d,lower,cap)
    if not ok:return 'guard',None,checks
    N=tuple(normalize(w,d)for w in W)
    if None in N:return 'guard',None,checks
    # Actual finite field invariance. Kruskal externally guarantees equality
    # of the multiset of rank-one tensor lines (including coefficients).
    assert sorted(N)==sorted(square(w)for w in N)
    if any(square(w)!=w for w in N):return 'no',None,checks
    assert cp_array(N,d)==tuple(T)
    return 'yes',N,checks
def trace_pair_core():
    a=(1,2);b=(1,3)
    T=cp_array((a*3,b*3),(2,2,2))
    assert T==(0,1,1,1,1,1,1,0)
    # S third-mode transform L=[1 1;1 0] maps trace to S;
    # inverse [0 1;1 1] sends its rank-three factors back.
    W=tuple(z[:4]+(z[5],z[4]^z[5])for z in PW.W3)
    assert cp_array(W,(2,2,2))==T
    return T,W
TRACE,TRACE3=trace_pair_core()
def family(n,t):
    assert n>=4 and 0<=2*t<=n
    V=[]
    for p in range(t):
        for a in (2,3):
            v=tuple(1 if i==2*p else a if i==2*p+1 else 0 for i in range(n))
            V.append(v)
    for p in range(2*t,n):V.append(tuple(int(i==p)for i in range(n)))
    w=tuple(xor(v[i]for v in V)for i in range(n)); assert all(x<2 for x in w)
    W=tuple(v*3 for v in V+[w]);T=cp_array(W,(n,n,n))
    assert all(x<2 for x in T)
    # explicit binary upper witness
    fixed=tuple(PW.embed(z,n,tuple(range(2*p,2*p+2)))for p in range(t)for z in TRACE3)+(w*3,)
    full=PW.diagwords(n,range(2*t,n))+fixed
    assert PW.cp(T,n,full,int.__and__)
    return T,W,fixed,full
def specialization(T,n,t,fixed,complete=True):
    k=n+1;d=n-2*t;u=k-len(fixed)
    assert u==n-3*t and 0<u<d
    oldT=PW.diag(d);_,old=NS.eqpoly(oldT,(d,)*3,u)
    subs={}
    for l,mode,i in product(range(k),range(3),range(n)):
        v=l*3*n+mode*n+i
        subs[v]=((l*3*d+mode*d+i-2*t,)if i>=2*t else 0)if l<u else fixed[l-u][mode*n+i]
    _,eq=NS.eqpoly(T,(n,)*3,k)
    cnt=0
    for q,(i,j,h) in enumerate(product(range(n),repeat=3)):
        expected=set(old[((i-2*t)*d+(j-2*t))*d+h-2*t])if min(i,j,h)>=2*t else set()
        assert PW.specialize(eq[q],subs)==expected;cnt+=1
    for q in range(3*n*k):
        v=subs[q];expected=set(old[d**3+v[0]])if isinstance(v,tuple)else set()
        assert PW.specialize(eq[n**3+q],subs)==expected;cnt+=1
    return u,cnt
def modecompose(w,n,L,R,Q):
    out=[]
    for mode,A in enumerate((L,R,Q)):
        v=w[mode*n:(mode+1)*n]
        out.extend(xor(v[j]for j in range(n)if row>>j&1)for row in A)
    return tuple(out)
def main():
    rng=Random(3175);checks=0;count=0;replay=0;largest=0
    for n in range(4,17):
        for t in set((0,1,n//4)):
            T,W,fixed,full=family(n,t);status,w,c=decide_identifiable(T,(n,)*3,W,(n,)*3)
            assert status==('yes'if t==0 else'no')and (w is None or PW.cp(T,n,w,int.__and__))
            assert concise(T,n)
            checks+=c;count+=1
            # arbitrary independent binary mode transformations + independent
            # GF4 rescaling and term permutation preserve actual normalized terms.
            maps=[random_inv(n,rng)for _ in range(3)]
            TW=conj_tensor(T,n,*maps)
            W1=[]
            for z in W:
                a,b=rng.randrange(1,4),rng.randrange(1,4)
                z=modecompose(z,n,*maps)
                W1.append(tuple(mul(x,a)for x in z[:n])+tuple(mul(x,b)for x in z[n:2*n])+tuple(mul(x,inv4(mul(a,b)))for x in z[2*n:]))
            rng.shuffle(W1)
            s1,w1,c1=decide_identifiable(TW,(n,)*3,W1,(n,)*3)
            assert status==s1 and c1==c
            assert w1 is None or PW.cp(TW,n,w1,int.__and__)
            replay+=1;checks+=c1;largest=max(largest,len(PW.pack4(W)))
            # a corrupted factor is rejected by genuine tensor equation check
            bad=list(W1);z=list(bad[0]);z[0]^=1;bad[0]=tuple(z)
            assert decide_identifiable(TW,(n,)*3,bad,(n,)*3)[0]=='guard'
            if t:
                u,q=specialization(T,n,t,fixed);print('n',n,'rank threshold',n+1,'pair orbits',t,'binary lower',max(n+2,n+t-1),'binary explicit upper',n+t+1,'remaining diagonal slots',u,'literal polynomial restriction rows',q,flush=True)
    print('actual positive/negative defect-one tensors',count,'binary mode/rescale permutation controls',replay,'all paid Kruskal minorizations',checks,'max paid extension bits',largest)
if __name__=='__main__':main()
