from itertools import product
from collections import Counter
from fractions import Fraction as Q
from random import Random
rng=Random(2751)
def affine(rows,offset,x):
    return sum((((x&r).bit_count()&1)^((offset>>i)&1))<<i for i,r in enumerate(rows))
# Exact true affine pairwise independence on all non-equal source pairs.
checks=0
for a in range(1,4):
 for b in range(1,3):
  maps=[(r,c) for r in product(range(1<<a),repeat=b) for c in range(1<<b)]
  for x in range(1<<a):
   for y in range(x+1,1<<a):
    cnt=Counter((affine(r,c,x),affine(r,c,y)) for r,c in maps)
    assert len(cnt)==1<<(2*b) and set(cnt.values())=={len(maps)//(1<<(2*b))}
    checks+=1
print(f'{checks} complete affine hash pairwise-independence tables')
# Actual irregular G/OWF fixtures; not secure, but exact good event and
# domination and all bit-predicate claims verified rather than assumed.
trials=0; good=0; contam=0
for n in (2,3,4,5):
    M=1<<n; m=n+1; J=1<<(n+2).bit_length()
    funcs=[list(range(M)),[0]*(M-1)+[1],[(r*r)%(1<<m) for r in range(M)], [rng.randrange(1<<m) for _ in range(M)]]
    for f in funcs:
        t=Counter(f)
        for y,ty in t.items():
            j=(ty-1).bit_length()+2;k=n-j+12
            mu=Q(ty,1<<j)
            assert Q(1,8)<=mu<=Q(1,4)
            for _ in range(200):
                gr=[rng.randrange(M) for _ in range(j)];go=rng.randrange(1<<j)
                hr=[rng.randrange(1<<m) for _ in range(k)];ho=rng.randrange(1<<k)
                z=affine(hr,ho,y)
                W=[r for r in range(M) if affine(gr,go,r)==0 and affine(hr,ho,f[r])==z]
                X=sum(f[r]==y for r in W)
                trials+=1
                assert int(X==1)>=X-X*(X-1)
                contam+=any(f[r]!=y for r in W)
                if len(W)==1 and f[W[0]]==y:
                    good+=1
                    bits=[int(any(r>>i&1 for r in W)) for i in range(n)]
                    r=sum(v<<i for i,v in enumerate(bits));assert r==W[0] and f[r]==y
                    assert Q(ty*(1<<k),M)==mu*(1<<12)<=1024
                    ys={f[r] for r in W};assert ys=={y}
print(f'{trials} actual irregular-map hash trials, {good} exact unique-seed reconstructions, {contam} contaminations')
# Exact state-iteration hybrid laws for tiny generators. For each test,
# compare total endpoint signed gap against sum of per-step gaps without
# asserting toy generators are secure.
hybrid=0
for g in product(range(8), repeat=4):
    # n=2. 2 steps, state 2 bits + appended two bits. i uniform first steps.
    distributions=[]
    for i in range(3):
        dist=Counter()
        for state in range(4):
            for prefix in range(1<<i):
                x=state;acc=prefix
                for j in range(i,2):
                    v=g[x];x=v&3;acc|=(v>>2)<<j
                dist[x|(acc<<2)]+=1
        distributions.append({v:Q(dist[v],4*(1<<i)) for v in range(16)})
    assert distributions[-1]=={v:Q(1,16) for v in range(16)}
    for _ in range(2):
        mask=rng.randrange(1<<16)
        p=[sum(d[v] for v in range(16) if mask>>v&1) for d in distributions]
        assert abs(p[-1]-p[0])<=2*max(abs(p[1]-p[0]),abs(p[2]-p[1]))
        hybrid+=1
print(f'{hybrid} exact finite iteration/hybrid computations')
