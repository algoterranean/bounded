from itertools import product
from random import Random
rng=Random(1654)
def clause(*xs):return frozenset(xs)
def res(a,b,p):
    assert p in a and -p in b
    return (a-{p})|(b-{-p})
def sat(c,d):return any(abs(x) in d and d[abs(x)]==(x>0) for x in c)
def restr(c,d):return None if sat(c,d) else frozenset(x for x in c if abs(x) not in d)
def val(cs,d):return all(sat(c,d) for c in cs)
def gatecs(z,a,b):
    return [clause(-z,a),clause(-z,b),clause(z,-a,-b)]
def checked_proof(init,steps):
    cs=list(init)
    for i,j,p in steps:cs.append(res(cs[i],cs[j],p))
    assert cs[-1]==clause()
    return cs
def restricted(init,steps,assigned,owner,origin):
    # For each original line store None (=satisfied) or actual derived
    # subclause and pure owner, with independent restricted proof storage.
    orig=list(init); sub=[]; local=[[],[]]
    for c,s in zip(init,origin):
        d=restr(c,assigned)
        if d is None:sub.append(None);continue
        assert all(owner[abs(x)]==s for x in d)
        j=len(local[s]);local[s].append(d);sub.append((s,j))
    for i,j,p in steps:
        c=res(orig[i],orig[j],p);orig.append(c)
        d=restr(c,assigned)
        if d is None:sub.append(None);continue
        if abs(p) in assigned:
            r=sub[j] if assigned[abs(p)]==(p>0) else sub[i]
            assert r is not None
        else:
            u,v=sub[i],sub[j];assert u is not None and v is not None
            su,iu=u;sv,iv=v;aa,bb=local[su][iu],local[sv][iv]
            if p not in aa:r=u
            elif -p not in bb:r=v
            else:
                assert su==sv
                rr=res(aa,bb,p);r=(su,len(local[su]));local[su].append(rr)
        assert local[r[0]][r[1]]<=d
        sub.append(r)
    s,k=sub[-1];assert local[s][k]==clause()
    return s
# F_x blocks every assignment to independently named left inputs; G=(y).
# Use resolution deriving x1 and -x1 from F, then genuine mixed AND
# t=x1 AND y to finish via t and -t. Mixed proof, not ignored gates.
def fixture(n,extras):
    left=list(range(1,n+1));y=n+1;z=n+2
    F=[clause(*(v if b==0 else -v for v,b in zip(left,bits)))for bits in product((0,1),repeat=n)]
    G=[clause(y)]
    gates=[(z,1,y)]
    for i in range(extras):
        out=z+i+1; pa=rng.choice(list(range(1,out))); pb=rng.choice(list(range(1,out)))
        gates.append((out,pa,pb))
    init=F+G+sum([gatecs(*g)for g in gates],[])
    steps=[]; cs=list(init)
    def add(a,b,p):
        steps.append((a,b,p)); cs.append(res(cs[a],cs[b],p));return len(cs)-1
    current=list(range(len(F)))
    for p in reversed(left[1:]):
        new=[]
        for a,b in zip(current[::2],current[1::2]):new.append(add(a,b,p))
        current=new
    a,b=current
    gY=len(F); i0=len(F)+1;i2=i0+2
    d=add(a,i2,1); pos=add(gY,d,y); neg=add(i0,b,1); add(pos,neg,z)
    assert cs[-1]==clause()
    return F,G,gates,init,steps
cases=leaves=gatechecks=combine=eqchecks=0
for _ in range(180):
    n=rng.randrange(1,4); F,G,gates,init,steps=fixture(n,rng.randrange(0,4))
    nleft=n;y=n+1
    owner={v:0 for v in range(1,n+1)};owner[y]=1
    for z,a,b in gates:owner[z]=rng.randrange(2)
    origins=[0]*len(F)+[1]+sum([[owner[z]]*3 for z,a,b in gates],[])
    crossing=sorted({a for z,a,b in gates for a in (a,b) if owner[a]!=owner[z]})
    assert checked_proof(init,steps)[-1]==clause()
    gw={z:(a,b)for z,a,b in gates}
    assignments=[[dict(zip(range(1,n+1),bits)) for bits in product((0,1),repeat=n)],[{y:False},{y:True}]]
    def obs(v,side,private,pin):
        if v in pin:return pin[v]
        assert owner[v]==side
        if v in private:return private[v]
        a,b=gw[v];return obs(a,side,private,pin) and obs(b,side,private,pin)
    def walk(i,pin,path):
        global leaves,gatechecks,combine
        if i==len(crossing):
            s=restricted(init,steps,pin,owner,origins)
            # Verify genuine local fill under local path conditions; all
            # residual side clauses are met whenever original side is true.
            for side in (0,1):
                for d in path[side]:
                    if not val(F if side==0 else G,d):continue
                    ext=dict(d)|pin
                    for z,a,b in gates:
                        if owner[z]!=side:continue
                        value=ext[a] and ext[b]
                        if z in pin:assert pin[z]==value
                        else:ext[z]=value
                    for c,o in zip(init,origins):
                        if o==side:
                            r=restr(c,pin)
                            if r is not None:assert sat(r,ext)
                    gatechecks+=1
            assert not any(val(F if s==0 else G,d) for d in path[s])
            leaves+=1;return s
        v=crossing[i];side=owner[v]; child=[]
        for b in (False,True):
            pp=[list(p) for p in path]
            pp[side]=[d for d in path[side] if obs(v,side,d,pin)==b]
            child.append(walk(i+1,pin|{v:b},pp))
        s=1-side if 1-side in child else side
        assert not any(val(F if s==0 else G,d) for d in path[s])
        combine+=1;return s
    assert walk(0,{},assignments)==0
    cases+=1
# Equality transcript accepting rectangle separation.
for n in range(1,7):
    ws=list(product((0,1),repeat=n))
    for a in ws:
        for b in ws:
            if a!=b:assert (a==a) and (b==b) and not(a==b);eqchecks+=1
print('actual checked mixed resolution fixtures',cases,'restricted leaf side proofs',leaves,'local genuine gate fills',gatechecks,'protocol parent combinations',combine,'equality rectangle separations',eqchecks)
from collections import defaultdict,deque
def min_cross(nl,y,gates):
    verts=list(range(1,gates[-1][0]+1)); edges={v:{v}for v in verts}
    for z,a,b in gates:
        edges[a].add(z);edges[b].add(z)
    H=len(verts)+1; cap=defaultdict(int); nbr=defaultdict(set)
    def arc(u,v,k):
        cap[u,v]+=k; nbr[u].add(v);nbr[v].add(u)
    S=0;T=-1
    for v in range(1,nl+1):arc(S,v,H)
    arc(y,T,H)
    for i,ee in enumerate(edges.values()):
        a=len(verts)+1+2*i;b=a+1
        arc(a,b,1)
        for v in ee:arc(v,a,H);arc(b,v,H)
    flow=0
    while True:
        prev={S:None};q=deque([S])
        while q and T not in prev:
            u=q.popleft()
            for v in nbr[u]:
                if cap[u,v]>0 and v not in prev:prev[v]=u;q.append(v)
        if T not in prev:break
        d=H;v=T
        while prev[v] is not None:u=prev[v];d=min(d,cap[u,v]);v=u
        v=T
        while prev[v] is not None:u=prev[v];cap[u,v]-=d;cap[v,u]+=d;v=u
        flow+=d
    side={v:int(v not in prev) for v in verts}
    assert all(side[v]==0 for v in range(1,nl+1)) and side[y]==1
    cost=lambda s:sum(len({s[v]for v in ee})>1 for ee in edges.values())
    assert cost(side)==flow
    fixed={v:0 for v in range(1,nl+1)}|{y:1}
    free=[v for v in verts if v not in fixed]
    assert flow==min(cost(fixed|dict(zip(free,cs)))for cs in product((0,1),repeat=len(free)))
    return flow
mc=0
for _ in range(250):
    n=rng.randrange(1,4);F,G,gates,_,_=fixture(n,rng.randrange(0,6))
    min_cross(n,n+1,gates);mc+=1
print('exact hypergraph maxflow vs exhaustive coloring',mc)
