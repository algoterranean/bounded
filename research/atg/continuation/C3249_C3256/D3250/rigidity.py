"""Retained derivative rigidity for actual ROOT3247 minimal binary CP."""
from pathlib import Path
import sys
from itertools import combinations
R0=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R0/'C3241_C3248/ROOT3247'))
import update3247 as U
P=U.P;W=U.W;N=U.N;ST=U.ST

def canonical_derivatives(R,sigma,n):
    s={j:sigma[x]for x,j in R.central.items()}
    s.update({j:sigma[x]for j,x in R.copies.items()})
    for j,i in R.auxiliaries:s[j]=s[i]
    a,b,c=R.dim
    # Pure old factors in final square, with all pad components zero.
    T=[]
    for i,(rs,cs) in enumerate(R.matrices):
        z=[0]*n;z[i]=1;z[c-1]=s[i]
        T.append((tuple(int(j in rs)for j in range(n)),tuple(int(j in cs)for j in range(n)),tuple(z)))
    return T,s

def xor(a,b):return tuple(x^y for x,y in zip(a,b))
def shear(a,b,axis):
    """If same axis factor, preserve paired CP by invertible rank-two shear."""
    assert a[axis]==b[axis]
    i,j=[x for x in range(3)if x!=axis]
    c=list(a);d=list(b)
    c[i]=xor(a[i],b[i]);d[j]=xor(a[j],b[j])
    return tuple(c),tuple(d)

def mix(terms,oldside,s0,q):
    T=list(terms);events=[]
    # Residual factors from different normalized blocks share constant slice:
    # these shears genuinely mix old block supports.
    ii=[i for i,t in enumerate(T)if t[2][s0-1] and sum(t[2])==1 and any(t[0][:oldside])]
    i,j=ii[0],ii[-1]
    T[i],T[j]=shear(T[i],T[j],2);events.append(('cross-core-block',i,j,2))
    # A second shear involving a derivative if actual shared factor exists.
    # Avoid requiring a nonexistent cross-padding factor identity.
    for i in range(q):
        found=False
        for j in range(q,len(T)):
            for ax in range(3):
                if T[i][ax]==T[j][ax] and all(T[i][d]!=T[j][d]for d in range(3)if d!=ax):
                    T[i],T[j]=shear(T[i],T[j],ax);events.append(('derivative-residual',i,j,ax));found=True;break
            if found:break
        if found:break
    # Pure padding factors in the matrix identity slice share e_s0;
    # their noncanonical basis is also checked by the padding projection.
    ii=[i for i,t in enumerate(T)if t[2][s0] and sum(t[2])==1]
    if len(ii)>=2:
        i,j=ii[:2];T[i],T[j]=shear(T[i],T[j],2);events.append(('equalizer',i,j,2))
    return list(reversed(T)),events

def extract_all(R,w):
    """Exact same algorithm as ST.extract_solution, also retaining copy/aux."""
    assert R.check_witness(w,U.mul2)
    a,b,c=R.dim; L=a+b+c;piv={}
    def reduce(v):
        out=0
        for p,(row,co) in sorted(piv.items()):
            if (v>>p)&1:v^=row;out^=co
        return v,out
    def push(v,i):
        v,co=reduce(v)
        if not v:return False
        p=(v&-v).bit_length()-1
        piv[p]=(v,co^(1<<i));return True
    d=len(R.matrices)
    for i,(rs,cs) in enumerate(R.matrices):
        assert push(sum(1<<(x*b+y)for x in rs for y in cs),i)
    for i in range(R.k):
        v=w[i*L:(i+1)*L]
        push(sum(1<<(x*b+y)for x,a0 in enumerate(v[:a])if a0 for y,b0 in enumerate(v[a:a+b])if b0),d+i)
    assert len(piv)==R.k
    v,co=reduce(sum(1<<i for i,x in enumerate(R.constants)if x));assert not v
    s={i:(co>>i)&1 for i in range(d)}
    assert all(ST.eval_eq(eq,s,U.mul2)for eq in R.normalized)
    return s

def audit(raw,data,terms,old):
    n0,D,R,P0,P1,F=data;n=P1.d[0];d=len(R.matrices)
    assert len(terms)==len(P1.terms) and P.check(P1.T,P1.d,terms,U.mul2)
    base=D.evaluate([0]*D.n,0,U.mul2);canon,s0=canonical_derivatives(R,base,n)
    Tset=set(terms);retained={i for i,t in enumerate(canon)if t in Tset}
    u,mix1=P.reverse(P1,terms,U.mul2,lambda _:1)
    v,mix0=P.reverse(P0,u,U.mul2,lambda _:1)
    # Pure old factors are literally retained after both pivot projections.
    for i in retained:
        assert tuple(t[:R.dim[j]]for j,t in enumerate(canon[i]))in v
    # Matrix factors of a minimum core CP must all be independent.
    # Native binary Gaussian rank of actual row⊗col matrices.
    M=[sum(1<<(j*R.dim[1]+k)for j,x in enumerate(t[0])if x for k,y in enumerate(t[1])if y)for t in v]
    assert P.rank(M)==R.k
    s=extract_all(R,P.pack(v))
    assert all(s[i]==s0[i]for i in retained)
    changed={i for i in s if s[i]!=s0[i]}
    assert changed.isdisjoint(retained)
    central_changed={x for x,j in R.central.items()if s[j]!=s0[j]}
    needed=sum(1+sum(x==y for y in R.copies.values())for x in central_changed)
    assert needed<=len(changed)<=len(canon)-len(retained)
    x=tuple(s[R.central[j]]for j in range(n0));assert N.raw_verify(raw,x) and s[R.central[n0]]==1
    shared=len(set(old)&set(terms));edits=len(terms)-shared
    assert edits>=len(canon)-len(retained)
    return len(retained),len(changed),needed,edits,x,mix0,mix1
