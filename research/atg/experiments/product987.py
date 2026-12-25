"""Literal local multilinear equation and matching controls for PI987."""
from itertools import product
from functools import lru_cache
from pathlib import Path
# Reuse direct finite-field implementation (definitions only).
exec(Path(__file__).with_name('trace975.py').read_text().split('cases=0; branches=0')[0])
def matching_count(k,N,forward):
    # k factors per block, k-1 equality edges; recurrence edge current plus neighbor.
    groups=[]
    for i in range(N):
        base=i*k
        groups.extend([ (base,base+j) for j in range(1,k) ])
        local=list(range(base,base+k))
        if forward and i<N-1: local.append(base+k)
        if not forward and i>0: local.extend(range(base-k,base-1))
        groups.append(tuple(local))
    @lru_cache(None)
    def dp(row,mask):
        if row==len(groups):return 1
        return sum(dp(row+1,mask|1<<j) for j in groups[row] if not (mask>>j)&1)
    return dp(0,0)
count=0
for k in range(2,6):
    for N in range(1,5):
        for forward in (False,True):
            assert matching_count(k,N,forward)==k**N
            count+=1
print('PASS',count,'exact SDR permanents')

def tests(p,f,k,N,tame,a=1):
    e=len(f)-1; zero=(0,)*e; one=(1,)+(0,)*(e-1)
    base=lambda c:(c%p,)+(0,)*(e-1)
    mult=lambda x,y:mul(x,y,f,p)
    def prod(xs):
        out=one
        for x in xs:out=mult(out,x)
        return out
    sub=lambda x,y:tuple((u-v)%p for u,v in zip(x,y))
    elems=list(product(range(p),repeat=e))
    pts=[(x,one) for x in elems]+[(one,zero)]
    # Enumerate all possible chains by local projective constraints on common representatives.
    def good(prev,cur):
        u,v=cur
        if tame:
            if prev is None:return True
            w,z=prev
            return mult(u,power(z,k,f,p))==mult(v,power(w,k,f,p))
        w,z=(one,one) if prev is None else prev
        lhs=mult(power(u,k,f,p),power(z,k-1,f,p))
        a1=prod((u,power(v,k-1,f,p),power(w,k-1,f,p)))
        a2=mult(power(v,k,f,p),power(z,k-1,f,p))
        return sub(sub(lhs,a1),a2)==zero
    chains=[()]
    for i in range(N):
        chains=[path+(cur,) for path in chains for cur in pts if good(path[-1] if path else None,cur)]
        # In the tame case potentially many paths, each uniquely determined by x0.
    if tame:
        chains=[path for path in chains if power(path[-1][0],k,f,p)==mult(base(a),power(path[-1][1],k,f,p))]
    expected=k**N if e%(k**N)==0 else 0
    assert len(chains)==expected,(p,e,k,N,len(chains),expected)
    # Expand all copied factors with distinct nonzero scale factors, check actual local constraints.
    scales=[x for x in elems if x!=zero]
    for j,path in enumerate(chains):
        assert all(u!=zero and v!=zero for u,v in path)
        xs=[[(mult(u,scales[(i*k+j+s)%len(scales)]),mult(v,scales[(i*k+j+s)%len(scales)])) for s in range(k)] for i,(u,v) in enumerate(path)]
        for i,block in enumerate(xs):
            for u,v in block[1:]: assert mult(block[0][0],v)==mult(block[0][1],u)
            us,vs=list(zip(*block))
            if tame:
                if i==N-1:
                    assert prod(us)==mult(base(a),prod(vs))
                else:
                    w,z=xs[i+1][0]
                    assert mult(w,prod(vs))==mult(z,prod(us))
            else:
                pu,pv=(list(zip(*xs[i-1][:-1])) if i>0 else ([one]*(k-1),[one]*(k-1)))
                assert sub(sub(mult(prod(us),prod(pv)),prod([us[0],*vs[1:],*pu])),mult(prod(vs),prod(pv)))==zero
    return len(chains)
cases=[
 (5,(0,1),2,2,True,2),(5,(3,0,1),2,1,True,2),(5,(3,0,0,0,1),2,2,True,2),
 (7,(0,1),3,2,True,3),(7,(4,0,0,1),3,1,True,3),
 (2,field(2,1),2,2,False,1),(2,field(2,2),2,1,False,1),(2,field(2,4),2,2,False,1),
 (3,field(3,1),3,2,False,1),(3,field(3,3),3,1,False,1)
]
print('PASS',len(cases),'finite-field local product-state cases;',sum(tests(*args) for args in cases),'actual scaled point branches')

# Random matched 2-local cycles, branches, unary loops over F2/F3:
# deliberately include singular and zero matrices.  Actual exhaustive local
# constraint search on F_(q²) (small projective product).
import random
rng=random.Random(987)
local_checks=0
for p,f in [(2,(1,1,1)),(3,(1,0,1))]:
    e=2;zero=(0,0);one=(1,0)
    pts=[(x,one) for x in product(range(p),repeat=e)]+[(one,zero)]
    def bil(x,y,M):
        r=[0,0]
        for i in range(2):
            for j in range(2):
                z=mul(x[i],y[j],f,p)
                r=[(a+M[2*i+j]*b)%p for a,b in zip(r,z)]
        return tuple(r)==zero
    for n in (2,3,4):
        for _ in range(20):
            matrices=[tuple(rng.randrange(p) for _ in range(4)) for _ in range(n)]
            # Edges on cycle; n=2 parallel, automatic SDR.
            assert any(all(bil(x[i],x[(i+1)%n],matrices[i]) for i in range(n)) for x in product(pts,repeat=n))
            local_checks+=1
    # rank2 companion of irreducible polynomial f(t)=t²+c1*t+c0; equation y=A x.
    # fixed line det(x,Ax) nonzero over Fp, some over F_(p²).
    A=((0,-f[0]%p),(1,-f[1]%p))
    def fixed(x):
        u,v=x
        av=tuple(tuple((A[i][0]*u[j]+A[i][1]*v[j])%p for j in range(e)) for i in range(2))
        return mul(u,av[1],f,p)==mul(v,av[0],f,p)
    base_pts=[((c,0),one) for c in range(p)]+[(one,zero)]
    assert not any(map(fixed,base_pts)) and any(map(fixed,pts))
print('PASS',local_checks,'matched 2-local cycle controls; sharp quadratic degree in F2,F3')
