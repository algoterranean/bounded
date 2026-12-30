"""Exact finite controls for source incidence pivots, diagonal power rank and primitive SNF precision."""
import itertools, math, random
random.seed(1435)

def vp(x,p):
    if x==0:return math.inf
    z=0
    while x%p==0:z+=1;x//=p
    return z

def rank_mod(a,p):
    a=[[x%p for x in row] for row in a];r=0
    if not a:return 0
    for j in range(len(a[0])):
        piv=next((i for i in range(r,len(a)) if a[i][j]),None)
        if piv is None:continue
        a[r],a[piv]=a[piv],a[r];m=pow(a[r][j],-1,p)
        a[r]=[x*m%p for x in a[r]]
        for i in range(r+1,len(a)):
            if a[i][j]:
                c=a[i][j];a[i]=[(x-c*y)%p for x,y in zip(a[i],a[r])]
        r+=1
        if r==len(a):break
    return r

pivot_checks=diag_checks=scalar_checks=primitive_checks=denom_checks=0
for _ in range(100):
    r=random.randint(1,5)
    # Synthetic reachable prefixes obeying terminal source polarity/witness condition.
    keys=list(range(r))+[random.randrange(r) for _ in range(random.randrange(0,9))]
    val=[set(random.sample(range(7),random.randrange(1,8))) for _ in range(r)]
    rows=[(a,v) for a in range(len(keys)) for v in range(7)]
    mat=[[int(keys[a]==j and v in val[j]) for j in range(r)] for a,v in rows]
    src_w=[min(val[j]) for j in keys]
    piv=[rows.index((keys.index(j),src_w[keys.index(j)])) for j in range(r)]
    assert [mat[i] for i in piv]==[[int(i==j) for j in range(r)] for i in range(r)]
    counts=[keys.count(j)*len(val[j]) for j in range(r)]
    assert counts==[sum(row[j] for row in mat) for j in range(r)]
    pivot_checks+=1

for _ in range(160):
    c=[random.randint(1,30) for _ in range(random.randint(1,3))]
    N=random.randint(1,3);p=random.choice([2,3,5,7]);b=random.randint(1,8);mod=p**b
    vals=[math.prod(x) for x in itertools.product(c,repeat=N)]
    I=[i for i,v in enumerate(vals) if vp(v,p)<b]
    B=[[(vals[i] if i==j else 0)+mod*random.randint(-5,5) for j in range(len(vals))] for i in range(len(vals))]
    factored=[[B[i][j]//p**vp(vals[i],p) for j in I] for i in I]
    assert rank_mod(factored,p)==len(I)
    assert sum(1 for v in vals if v%mod)!=0 or not I
    assert len(I)==sum(1 for v in vals if v%mod)
    diag_checks+=1

# Scalar congruence criterion on small rings per tensor coordinate.
for p in [2,3,5]:
    for B in range(1,4):
        mod=p**B
        for _ in range(100):
            a=random.randrange(0,50);s=random.randrange(0,50)
            exists=any((s*x-a)%mod==0 for x in range(mod))
            cond=vp(a,p)>=min(B,vp(s,p))
            assert exists==cond
            scalar_checks+=1

# Primitive target: one unit-valuation coordinate, bad coordinate keeps
# an obstruction of constant precision using (bad,unit,...,unit).
for _ in range(500):
    m=random.randint(1,5);p=random.choice([2,3,5]);r=random.randrange(m+1)
    t=[random.randint(0,30) for _ in range(m)];t[random.randrange(m)]=1
    s=[random.randint(1,30) for _ in range(r)]
    bad=[i for i in range(m) if t[i] and (i>=r or vp(t[i],p)<vp(s[i],p))]
    if not bad:continue
    j=bad[0];i=next(i for i in range(m) if vp(t[i],p)==0);bound=vp(t[j],p)
    for N in range(1,7):
        tup=[j]+[i]*(N-1)
        a=sum(vp(t[z],p) for z in tup)
        b=math.inf if any(z>=r for z in tup) else sum(vp(s[z],p) for z in tup)
        assert a==bound and a<min(bound+1,b)
        primitive_checks+=1
# Exact rational-lift denominator exponent scales on all tensor words.
for _ in range(180):
    p=random.choice([2,3,5]);r=random.randint(1,4)
    s=[random.randint(1,25) for _ in range(r)]
    t=[random.randint(1,25) for _ in range(r)]
    delta=[vp(x,p)-vp(y,p) for x,y in zip(s,t)]
    for N in range(1,4):
        brute=max(0,max(sum(z) for z in itertools.product(delta,repeat=N)))
        assert brute==N*max(0,max(delta))
        denom_checks+=1
print(f'Exact finite controls: {pivot_checks} incidence splitting/count factors, {diag_checks} congruent power rank minors, {scalar_checks} scalar modulus comparisons, {primitive_checks} primitive tensor-power obstruction tuples, {denom_checks} denominator exponents.')
