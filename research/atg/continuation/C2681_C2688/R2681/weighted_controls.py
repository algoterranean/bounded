"""Finite controls for actual positive per-source coefficient masks.
Source rows may be noncanonical bitstrings; value is row word length."""
import itertools,random
r=random.Random(2681)
n=4
edges=list(itertools.combinations(range(n),2))
graphs=[set(e for e,b in zip(edges,bits) if b)
        for bits in itertools.product((0,1),repeat=len(edges))]
def length(x): return len(x.rstrip("0"))
def coeff(cap):
    v=r.randrange(1,cap+1)
    return "".join(str(r.randrange(2)) for _ in range(v-1))+"1"+"0"*(cap-v)
def read(pin,g,a,b,cap,raw):
    typ,v=pin
    if typ=="g": return a[v],b[v]
    on=(v in g) if typ=="e" else bool(v)
    masked=raw if on else "0"*cap
    return length(masked),on
rows=outputs=clips=cases=guard=0
for _ in range(24):
    h=r.randrange(1,16); cap=r.randrange(1,17)
    def pin(i):
        t=r.randrange(3)
        if t==0: return ("c",r.randrange(2))
        if t==1 or not i: return ("e",r.choice(edges))
        return ("g",r.randrange(i))
    desc=[(r.randrange(2),pin(i),pin(i),coeff(cap),coeff(cap)) for i in range(h)]
    out=pin(h); co=coeff(cap)
    for g in graphs:
        a=[]; b=[]
        for op,x,y,px,py in desc:
            assert length(px)>0 and length(py)>0; guard+=2
            ax,bx=read(x,g,a,b,cap,px)
            ay,by=read(y,g,a,b,cap,py)
            ar=ax*ay if op else ax+ay
            bo=bx and by if op else bx or by
            a.append(min(cap,ar)); b.append(bo)
            assert bool(a[-1])==b[-1]
            clips+=ar>cap;rows+=1
        assert bool(read(out,g,a,b,cap,co)[0])==read(out,g,a,b,cap,co)[1]
        cases+=1;outputs+=1;guard+=1
# If the coefficient positivity guard is violated, a true graph edge may
# vanish. That is why the literal statement includes all-row positivity.
assert read(("e",edges[0]),{edges[0]},[],[],3,"000")== (0,True)
print("weighted graphs",cases,"rows",rows,"clips",clips,"output",outputs,"positive bank guards",guard,"bad coefficient counterexample PASS")
