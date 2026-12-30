"""Ordinary nonnegative integer DAG/Boolean normalization controls on actual
simple graphs. Also check unit graph-source values and clipped evaluations.
Not a substitute for the actual kernel object derivation."""
import itertools,random
r=random.Random(2673)
n=4
edges=list(itertools.combinations(range(n),2))
graphs=[set(e for e,b in zip(edges,bits) if b)
        for bits in itertools.product((0,1),repeat=len(edges))]
rows=cases=out=exact=0
for _ in range(32):
    h=r.randrange(1,13)
    cap=r.randrange(1,10)
    def pin(i):
        t=r.randrange(3)
        if t==0: return ("c",r.choice([0,0,1,2,3,9]))
        if t==1 or not i: return ("e",r.choice(edges))
        return ("g",r.randrange(i))
    ops=[(r.randrange(2),pin(i),pin(i)) for i in range(h)]
    opout=pin(h)
    for g in graphs:
        a=[]; b=[]; c=[]
        def read(p,vs,kind):
            t,v=p
            if t=="e": return int(v in g)
            if t=="g": return vs[v]
            if kind=="a": return v
            return int(v!=0)  # normalize original positive constants
        for d,x,y in ops:
            av,bv=read(x,a,"a"),read(y,a,"a")
            cx,cy=read(x,c,"c"),read(y,c,"c")
            bx,by=bool(read(x,b,"b")),bool(read(y,b,"b"))
            a.append(av*bv if d else av+bv)
            c.append(min(cap,cx*cy if d else cx+cy))
            b.append(bx and by if d else bx or by)
            assert bool(a[-1])==bool(c[-1])==b[-1]
            rows+=1
            exact+=int(a[-1]==c[-1])
        assert bool(read(opout,a,"a"))==bool(read(opout,b,"b"))==bool(read(opout,c,"c"))
        out+=1
        cases+=1
print("32 ordinary shared arithmetic DAGs on 64 simple graphs; graph cases",cases,
      "row support checks",rows,"exact-value coincidences",exact,"output checks",out)
