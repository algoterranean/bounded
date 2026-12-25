"""Finite controls for the sparse radical and reversible contour in Z1004."""
from itertools import product
from random import Random
rng=Random(1004)

def rad_case(m,H,q):
    perms=[rng.sample(range(m),m) for _ in range(H)]
    n=m*(H+1); s=2*n; adj=[{} for _ in range(s+1)]
    def edge(u,v,a): adj[u][v]=a%q;adj[v][u]=-a%q
    for u in range(n):edge(u,n+u,1)
    for t,p in enumerate(perms,1):
        for r in range(m):edge(t*m+p[r],n+(t-1)*m+r,-1)
    r0=rng.randrange(m);edge(r0,s,-1)
    path=[s]; prev=None
    while True:
        nxt=[v for v in adj[path[-1]] if v!=prev]
        if not nxt:break
        assert len(nxt)==1
        prev=path[-1];path.append(nxt[0])
        assert len(set(path))==len(path)
    assert (len(path)-1)%2==0 and max(map(len,adj))<=2
    x=[0]*(s+1);x[s]=1
    for k in range(1,len(path),2):
        a,b,c=path[k-1:k+2]
        x[c]=-adj[b][a]*x[a]*pow(adj[b][c],-1,q)%q
    assert all(sum(a*x[j] for j,a in row.items())%q==0 for row in adj)
    assert x[:n]==[0]*n
    state=r0
    for t in range(H+1):
        assert x[n+t*m:n+(t+1)*m]==[int(r==state) for r in range(m)]
        if t<H: state=perms[t][state]

def contour(f,T,r0):
    m=len(f);V=[(t,r) for t in range(T+1) for r in range(m)]
    edges=[((t,r),(t-1,f[r])) for t in range(1,T+1) for r in range(m)]
    darts={a for e in edges for a in (e,e[::-1])}
    def phi(d,ds):
        u,v=d;out=sorted(a for a in ds if a[0]==v)
        return out[(out.index((v,u))+1)%len(out)]
    d=((T,r0),(T-1,f[r0]));walk=[d]
    while True:
        d=phi(d,darts)
        if d==walk[0]:break
        assert d not in walk;walk.append(d)
    U=set(walk);ds=darts.copy()
    for v in sorted(V,reverse=True):
        if v[0]==0:continue
        out=[a for a in ds if a[0]==v];assert len(out)==1
        a=out[0];b=a[::-1]
        assert (a in U)==(b in U)
        ds.remove(a);ds.remove(b)
        assert all((a in U)==(phi(a,ds) in U) for a in ds)
    assert not ds
    vv=[walk[0][0]]+[b for a,b in walk]
    hit=next(i for i,v in enumerate(vv) if v[0]==0);vv=vv[:hit+1]
    first=[next(v[1] for v in vv if v[0]==t) for t in range(T+1)]
    assert first[T]==r0 and all(first[t-1]==f[first[t]] for t in range(1,T+1))
    for i,a in enumerate(vv):
        for j,b in enumerate(vv[i+1:],i+1):
            if a[0]==b[0] and all(v[0]>a[0] for v in vv[i+1:j]):assert a==b

for q in [2,3,5,7]:
    for _ in range(30):rad_case(rng.randrange(1,9),rng.randrange(1,9),q)
cases=0
for m in range(1,5):
    for f in product(range(m),repeat=m):
        for T,r in product(range(1,4),range(m)):
            contour(f,T,r);cases+=1
print(f"PASS 120 sparse alternating radicals; {cases} exhaustive small layered contours with leaf-splicing and first-parent recovery")
