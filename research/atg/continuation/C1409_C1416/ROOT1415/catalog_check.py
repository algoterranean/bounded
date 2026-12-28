import itertools, random
P=3
rng=random.Random(1415)
def rref(rows,cols=None):
    a=[[v%P for v in r] for r in rows]
    if cols is None: cols=len(a[0]) if a else 0
    i=0
    for j in range(cols):
        p=next((k for k in range(i,len(a)) if a[k][j]),None)
        if p is None: continue
        a[i],a[p]=a[p],a[i]
        inv=pow(a[i][j],-1,P); a[i]=[(q*inv)%P for q in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]:
                c=a[k][j];a[k]=[(x-c*y)%P for x,y in zip(a[k],a[i])]
        i+=1
        if i==len(a):break
    return a[:i]
def row_dp(ts):
    if not ts:return []
    row=rref([[c for c,v in ts]])
    for i in range(len(ts[0][1])):
        row=rref([[(x*ts[j][1][i][bit])%P for j,x in enumerate(r)] for r in row for bit in (0,1)])
    return row
def prod(xs):
    v=1
    for x in xs:v=v*x%P
    return v
def expand_rows(ts):
    if not ts:return []
    return rref([[c*prod([v[i][bits[i]] for i in range(len(bits))])%P for c,v in ts] for bits in itertools.product((0,1),repeat=len(ts[0][1]))])
def multiply(t,u):
    c,v=t;d,w=u
    return c*d%P,tuple((a*r%P,(a*s+b*r+b*s)%P) for (a,b),(r,s) in zip(v,w))
def eval_t(t,x):c,v=t;return c*prod([(a+b*z)%P for (a,b),z in zip(v,x)])%P
def trans(ts,v):
    return [sum(a*b for a,b in zip(row,v))%P for row in row_dp(ts)]
controls=0
for n in range(1,9):
    for _ in range(60):
        ts=[(rng.randrange(P),tuple((rng.randrange(P),rng.randrange(P)) for i in range(n))) for j in range(rng.randrange(2,15))]
        assert row_dp(ts)==expand_rows(ts)
        controls+=1
prodctrl=0
for n in range(1,9):
    for _ in range(30):
        t,u=[(rng.randrange(P),tuple((rng.randrange(P),rng.randrange(P)) for i in range(n))) for j in range(2)]
        z=multiply(t,u)
        for x in itertools.product((0,1),repeat=n):
            assert eval_t(z,x)==eval_t(t,x)*eval_t(u,x)%P
            prodctrl+=1
# Long product p=prod x, inputs p and 1-p (a consistent polynomial-encoding contradiction),
# then p and each (1-x_i), no degree cap: multiply 1-x_i by product of other x's or
# use 1-p style telescoping catalog and linearized sums.
# For genuine CNF contradiction: unit x_i all true and long clause (¬x_1∨...∨¬x_n).
# violation polys: (1-x_i) and p=prod_i x_i; multiplier g_i=prod_{j<i} x_j,
# telescoping 1-p=sum_i g_i(1-x_i).
def lincoords(ts,groups):
    rows=row_dp(ts)
    vecs=[]
    for inds in groups:
        v=[0]*len(ts)
        for idx in inds:v[idx]=(v[idx]+1)%P
        vecs.append([sum(x*y for x,y in zip(row,v))%P for row in rows])
    return vecs
def rank(vs):return len(rref(vs))
catalog_ctrl=0
for n in [2,4,8,16,32,64,96]:
    one=(1,tuple((1,0) for _ in range(n)))
    prodall=(1,tuple((0,1) for _ in range(n)))
    cs=[(1,tuple((1,2) if j==i else (1,0) for j in range(n))) for i in range(n)]
    ms=[(1,tuple((0,1) if j<i else (1,0) for j in range(n))) for i in range(n)]
    qs=[multiply(m,c) for m,c in zip(ms,cs)]
    ts=[one,prodall]+cs+qs
    vs=lincoords(ts,[[i] for i in range(len(ts))])
    assert [sum(row)%P for row in zip(vs[1],*vs[2+n:])]==vs[0]
    assert rank(vs[1:2]+vs[2+n:])==rank(vs[1:2]+vs[2+n:]+vs[:1])
    catalog_ctrl+=1
print(f"row-space exact controls={controls}; Boolean local product evaluations={prodctrl}; high-degree telescoping CNF catalog controls={catalog_ctrl}")
def nullspace(rows,n):
    rr=rref(rows,n)
    piv=[next(j for j,x in enumerate(row) if x) for row in rr]
    out=[]
    for free in range(n):
        if free in piv:continue
        v=[0]*n;v[free]=1
        for i,j in enumerate(piv):v[j]=-rr[i][free]%P
        out.append(v)
    return out
def intersect(a,b,n):
    return nullspace(nullspace(a,n)+nullspace(b,n),n)
def coeff_in(S,v):
    n=len(v);m=len(S)
    a=[row[:] + [int(i==j) for j in range(m)] for i,row in enumerate(S)]
    rr=rref(a,n)
    residual=v[:];out=[0]*m
    for row in rr:
        j=next(i for i,x in enumerate(row[:n]) if x)
        k=residual[j]
        residual=[(x-k*y)%P for x,y in zip(residual,row[:n])]
        out=[(x+k*y)%P for x,y in zip(out,row[n:])]
    assert not any(residual)
    return out
def saturate(S,M,init,one):
    # S is a list of rank-one tensors; clause generators init are indices in S.
    # Uses full implicit tensor coordinate DP for S and all individual products.
    m=len(S);ts=S+[multiply(g,f) for g in M for f in S]
    vs=lincoords(ts,[[i] for i in range(len(ts))])
    ss=vs[:m];n=len(ss[0])
    L=rref([ss[i] for i in init],n)
    while True:
        images=[]
        for f in L:
            cf=coeff_in(ss,f)
            for j in range(len(M)):
                images.append([sum(cf[k]*vs[m+j*m+k][l] for k in range(m))%P for l in range(n)])
        new=rref(L+intersect(ss,images,n),n)
        if len(new)==len(L):break
        L=new
    return rank(L+[ss[one]])==rank(L)
closure_ctrl=0
for n in range(1,5):
    mono=[(1,tuple((0,1) if (m>>i)&1 else (1,0) for i in range(n))) for m in range(2**n)]
    xs=[mono[1<<i] for i in range(n)]
    for _ in range(14):
        clauses=[]
        for j in range(rng.randrange(1,9)):
            inds=rng.sample(range(n),rng.randrange(0,n+1))
            clauses.append([(i,rng.randrange(2)) for i in inds])
        cs=[(1,tuple(next(((1,2) if pos else (0,1)) for j,pos in clause if j==i) if any(j==i for j,pos in clause) else (1,0) for i in range(n))) for clause in clauses]
        satisfiable=any(all(eval_t(c,x)==0 for c in cs) for x in itertools.product((0,1),repeat=n))
        S=mono+cs
        assert saturate(S,xs,list(range(len(mono),len(S))),0)==(not satisfiable)
        closure_ctrl+=1
for n in [2,4,6]:
    one=(1,tuple((1,0) for i in range(n)))
    allx=(1,tuple((0,1) for i in range(n)))
    cs=[(1,tuple((1,2) if j==i else (1,0) for j in range(n))) for i in range(n)]
    ms=[(1,tuple((0,1) if j<i else (1,0) for j in range(n))) for i in range(n)]
    qs=[multiply(m,c) for m,c in zip(ms,cs)]
    S=[one,allx]+cs+qs
    assert saturate(S,ms,[1]+list(range(2,2+n)),0)
    closure_ctrl+=1
print(f"actual implicit-catalog closure/truth controls={closure_ctrl}")
