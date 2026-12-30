"""Czerner selector-first bad order on exact strict-3 H; cubic -1 place."""
from pathlib import Path
import itertools,collections,math,sys
P=Path(__file__).resolve().parents[2]/'C2873_C2880/G2876/controls.py'
ns={'__file__':str(P)};s=P.read_text();exec(s[:s.index('# small enough fixture')],ns)
build,canon,raw,sat=(ns[x] for x in ('build','canon','raw','sat'))
Q=Path(__file__).resolve().parents[2]/'C2865_C2872/G2868/controls.py'
ds={'__file__':str(Q)};s=Q.read_text();exec(s[:s.index('total=0')],ds)
R,C,ev=(ds[x] for x in ('R','C','ev'))
def strict(F,n,r):
    B,rows,chain,aa,owner,N=build(F,n,r)
    pads=[];strict=[]
    for c in rows:
        if len(c)==2:
            N+=1;pads.append(N)
            strict.extend((canon((*c,N)),canon((*c,-N))))
        else:strict.append(c)
    order=pads+[b[2] for b in B]+aa+[b[3] for b in B]
    return strict,B,order,N
def actual_projection(F,n,r):
    H,B,order,N=strict(F,n,r)
    A=collections.Counter(H);maxsupport=0;maxmult=0
    rem=list(range(1,N+1))
    for e in order:
        A=R(A,e);rem.remove(e)
        # actual all remaining cleanup, including unrelated duplicate signs
        # Identity macrosteps on variables occurring at most once per
        # clause are exact C_x no-ops; only repeated absolute literal IDs
        # require work and cannot introduce new repetitions.
        need={x for c in A for x,k in collections.Counter(map(abs,c)).items() if k>1}
        for x in rem:
            if x in need:A=C(A,x)
        maxsupport=max(maxsupport,len(A));maxmult=max(maxmult,max(A.values(),default=0))
    assert rem==list(range(1,2*n+1))
    # Integer B evaluation, not modular proxy.
    def Bval(a):
        return sum(k*math.prod(1-a[l] if l>0 else a[-l]**3 for l in c) for c,k in A.items())
    exact=0;checks=0
    for x in itertools.product((0,1),repeat=2*n):
        env=dict(zip(rem,x))
        weight=math.prod(2 if all(bool(env[abs(l)])==(l>0) for l in C0) else 1 for _,C0,t,s,cs in B)
        assert Bval(env)==weight
        exact+=2**x.count(0)*(-1)**x.count(1)*weight
        checks+=1
    neg=Bval({i:-1 for i in rem})
    assert neg==exact
    b=2**r
    W=sum(2**x.count(0)*(-1)**x.count(1) for x in itertools.product((0,1),repeat=n)
          if all(not all(x[l-1] for l in c) for c in F))
    # Signed higher digits may borrow, but lowest residue equals W² exactly.
    assert W*W<b and neg%b==W*W
    # Exact CRT-style reduction for coefficient value, actual sum/cubic polynomial.
    for p in (3,5,17,257):assert ev(A,{i:p-1 for i in rem},p)==neg%p
    print('actual strict H projection',N,'vars',len(H),'clauses',len(order),'R macros',
          'final distinct',len(A),'maximum support',maxsupport,'max multiplicity bits',maxmult.bit_length(),
          'Boolean checks',checks,'minus1 eval',neg,'low square',W*W)
actual_projection([(1,2)],2,8)
actual_projection([(1,2),(2,3)],3,12)
# Clone interpolation: exact model-count polynomial squared (weighted gap sign
# lost harmlessly). Boolean local partition identity derived above.
from fractions import Fraction as Q
def wgap(E,n):
    return sum(2**x.count(0)*(-1)**x.count(1) for x in itertools.product((0,1),repeat=n)
          if all(not(x[a] and x[b]) for a,b in E))
def clone(E,n,t):
    return [(a*t+i,b*t+j) for a,b in E for i in range(t) for j in range(t)],n*t
def lerp(points,x):
    return sum(y*math.prod((x-a)/(z-a) for a,_ in points if a!=z) for z,y in points)
for edges,n in [([(0,1)],2), ([(0,1),(1,2)],3)]:
    points=[]
    for t in range(1,2*n+2):
        ee,nn=clone(edges,n,t)
        w=wgap(ee,nn)
        x=Q(1,2**t)-1;y=Q(w*w,2**(2*nn));points.append((x,y))
    v=lerp(points,Q(1))
    assert v.denominator==1
    z=math.isqrt(v.numerator)
    count=sum(all(not(x[a] and x[b]) for a,b in edges) for x in itertools.product((0,1),repeat=n))
    assert z*z==v and z==count
    print('weighted-square interpolation',n,'vertices',len(points),'distinct points, #IS',z)
# Matching family: exact exponentially many cleaned residual clause supports.
for m in (1,2,3):
    F=[(2*i+1,2*i+2) for i in range(m)]
    H,B,order,N=strict(F,2*m,2);A=collections.Counter(H);rem=list(range(1,N+1))
    for e in order:
        A=R(A,e);rem.remove(e)
        need={x for c in A for x,k in collections.Counter(map(abs,c)).items() if k>1}
        for x in rem:
            if x in need:A=C(A,x)
    assert len(A)==4**(2*m)
    print('matching selector-first cleaned support',m,'edges per copy',len(A),'distinct expected',4**(2*m))
