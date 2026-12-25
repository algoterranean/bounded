"""Finite synthetic control of E573 relative-word diagnostic identities.
Not an actual PV-ground-stage, Horn support or EF proof checker."""
from itertools import product
from random import Random
rng=Random(573)

def app(x,w):
    for e in w:x=2*x+int(e)
    return x

def normalize(i,p,j,q):
    while p and q:
        if p[-1]!=q[-1]:return None
        p,q=p[:-1],q[:-1]
    if p:return i,j,p # append p to i gives j
    return j,i,q

def diagnostic(n,eq,ne):
    edges=[]
    for i,p,j,q in eq:
        e=normalize(i,p,j,q)
        if e is None:return "suffix",None
        edges.append(e)
    adj=[[] for _ in range(n)]
    for i,j,w in edges:
        adj[i].append((j,w,1))
        adj[j].append((i,w,-1))
    seen=set(); rel={}
    for start in range(n):
        if start in seen:continue
        delta={start:0};todo=[start]
        while todo:
            i=todo.pop()
            for j,w,d in adj[i]:
                dd=delta[i]+d*len(w)
                if j in delta:
                    if delta[j]!=dd:return "length",None
                else:delta[j]=dd;todo.append(j)
        root=min(delta,key=lambda i:delta[i]);a={root:""};todo=[root]
        while todo:
            i=todo.pop()
            for j,w,d in adj[i]:
                if d==1:b=a[i]+w
                else:
                    if not a[i].endswith(w):return "suffix",None
                    b=a[i][:len(a[i])-len(w)] if w else a[i]
                assert len(b)==delta[j]-delta[root]
                if j in a:
                    if a[j]!=b:return "suffix",None
                else:a[j]=b;todo.append(j)
        for i in a:rel[i]=(root,a[i]);seen.add(i)
    for i,p,j,q in ne:
        r,a=rel[i];s,b=rel[j]
        if r==s and a+p==b+q:return "diseq",None
    return "ok",rel

cases=0;fail={"suffix":0,"length":0,"diseq":0};valid=0; rel_checks=0
for _ in range(350):
    n=rng.randrange(1,4)
    words=["","0","1","00","01","10","11"]
    def expr():return rng.randrange(n),rng.choice(words)
    E=[];D=[]
    if rng.random()<.35:
        seed=[rng.randrange(1,13) for i in range(n)]
        for _ in range(rng.randrange(1,9)):
            i,p=expr();j,q=expr()
            (E if app(seed[i],p)==app(seed[j],q) else D).append((i,p,j,q))
    else:
        for _ in range(rng.randrange(1,9)):
            i,p=expr();j,q=expr()
            (E if rng.random()<.7 else D).append((i,p,j,q))
    kind,rel=diagnostic(n,E,D);cases+=1
    if kind!="ok":fail[kind]+=1
    for x in product(range(1,13),repeat=n):
        if not all(app(x[i],p)==app(x[j],q) for i,p,j,q in E):continue
        if not all(app(x[i],p)!=app(x[j],q) for i,p,j,q in D):continue
        assert kind=="ok"
        valid+=1
        for i,(r,a) in rel.items():assert x[i]==app(x[r],a);rel_checks+=1
        for i,(r,a) in rel.items():
            for j,(s,b) in rel.items():
                if r==s:
                    for p in ("","0","1"):
                        for q in ("","0","1"):
                            assert (app(x[i],p)==app(x[j],q))==(a+p==b+q)
                            rel_checks+=1
print(f"fragments={cases} diagnostics={fail} satisfying_bounded_assignments={valid} relative_checks={rel_checks}")
