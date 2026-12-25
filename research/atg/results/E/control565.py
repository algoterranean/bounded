"""Synthetic exact support-separator negative certificates, plus weighted
first-mismatch ordering. No actual native W, PV or complete ground-stage solve."""
from itertools import product,combinations,permutations
from math import ceil,log2
from random import Random
rng=Random(565)

def comps(E):
    groups=[]; todo=set(range(len(E)))
    while todo:
        i=todo.pop(); group=[i]; stack=[i]
        while stack:
            a=stack.pop(); A=dict(E[a][1])
            nxt=[j for j in todo if any(i in A and A[i]!=r for i,r in E[j][1])]
            for j in nxt:todo.remove(j);group.append(j);stack.append(j)
        groups.append([E[j] for j in group])
    return groups

def restr(E,i,r):
    out=[]
    for tag,req in E:
        d=dict(req)
        if i in d and d[i]!=r:continue
        out.append((tag,tuple((j,s) for j,s in req if j!=i)))
    return out

def sep(E):
    n=len(E)
    for k in range(n+1):
        for ids in combinations(range(n),k):
            rest=[x for i,x in enumerate(E) if i not in ids]
            if all(len(C)<=n//2 for C in comps(rest)):
                return [E[i][0] for i in ids]
    raise AssertionError

def solve(E,q,width):
    if not E:return True,None
    for tag,req in E:
        if not req:return False,("hit",tag,req)
    tags=sep(E);width[0]=max(width[0],len(tags))
    def process(F,todos):
        if not F:return True,None
        for tag,req in F:
            if not req:return False,("hit",tag,req)
        if not todos:
            C=comps(F); touch={}
            for h,G in enumerate(C):
                for tag,req in G:
                    for i,r in req:touch.setdefault(i,[]).append((h,r))
            shared={i for i,v in touch.items() if len({h for h,r in v})>1}
            for i in shared:assert len({r for h,r in touch[i]})==1
            C=[[e for e in G if not shared.intersection(dict(e[1]))] for G in C]
            for G in C:
                s,p=solve(G,q,width)
                if not s:return False,p
            return True,None
        tag=todos[0]; found=[e for e in F if e[0]==tag]
        if not found:return process(F,todos[1:])
        req=found[0][1];children={}
        for i,r in req:
            for a in range(q):
                if a==r:continue
                ok,p=process(restr(F,i,a),todos[1:])
                if ok:return True,None
                children[i,a]=p
        return False,("hit_or_branch",tag,req,children)
    return process(E,tags)

def trace(p,x):
    if p[0]=="hit":return p[1],0
    _,tag,req,children=p
    for count,(i,r) in enumerate(req,1):
        if x[i]!=r:
            tag,n=trace(children[i,x[i]],x);return tag,count+n
    return tag,len(req)

systems=unsat=paths=0
for _ in range(180):
    n,q=rng.randrange(1,5),rng.randrange(2,4)
    E=[]
    for j in range(rng.randrange(1,11)):
        req=tuple(sorted((i,rng.randrange(q)) for i in rng.sample(range(n),rng.randrange(1,min(3,n)+1))))
        E.append((j,req))
    width=[0]
    s,p=solve(E,q,width)
    def matched(req,x):return all(x[i]==r for i,r in req)
    actual=any(not any(matched(R,x) for _,R in E) for x in product(range(q),repeat=n))
    assert s==actual;systems+=1
    if not s:
        unsat+=1
        k=max(len(R) for _,R in E)
        for x in product(range(q),repeat=n):
            tag,count=trace(p,x)
            assert matched(dict(E)[tag],x)
            assert count<=k*width[0]*ceil(log2(len(E)+1))
            paths+=1
orders=0
for _ in range(250):
    k=rng.randrange(1,8); w=[rng.randrange(20) for i in range(k)];M=[rng.randrange(20) for i in range(k)];Z=rng.randrange(20)
    def cost(p):
        t=0;worst=0
        for i in p:t+=w[i];worst=max(worst,t+M[i])
        return max(worst,t+Z)
    assert cost(sorted(range(k),key=lambda i:-M[i]))==min(map(cost,permutations(range(k))))
    orders+=1
print(f"systems={systems} unsat={unsat} actual_trace_paths={paths} weighted_order_checks={orders}")
