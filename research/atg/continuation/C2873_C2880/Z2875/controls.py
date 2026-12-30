"""Fixed-order shared proof counting: actual raw CNF and every input prefix."""
import itertools,random
rng=random.Random(2875); p=65537
prefixes=0; fibers=0; contractions=0
for _ in range(64):
    n=2;m=2;t=n; N=n+1+m
    gates=[]
    for j in range(N,N+2):
        op=rng.choice(["copy","not","all","any"])
        choices=[i for i in range(j) if i!=t]
        xs=[rng.choice(choices) for _ in range(1 if op in {"copy","not"} else 2)]
        gates.append((j,op,xs))
    def row(y,op,x):
        if op=="copy":return [[(y,False),(x[0],True)],[(y,True),(x[0],False)]]
        if op=="not":return [[(y,False),(x[0],False)],[(y,True),(x[0],True)]]
        if op=="all":return [[(y,False),(a,True)] for a in x]+[[(y,True)]+[(a,False) for a in x]]
        return [[(y,True),(a,False)] for a in x]+[[(y,False)]+[(a,True) for a in x]]
    out=gates[-1][0]; top=N+len(gates); h=[c for y,op,x in gates for c in row(y,op,x)]+[[(out,True)]]
    # Preserve every input/witness coordinate with harmless Boolean tautology.
    h += [[(j,True),(j,False)] for j in range(top) if j!=t]
    F=[[(t,True)],[(t,False)]]+h
    raw="".join("000"+"".join(("010" if b else "011")+"100"*(j+1)+"101" for j,b in c)+"001" for c in F)+"1"
    z=0; parsed=[]
    while z<len(raw)-1:
        assert raw[z:z+3]=="000";z+=3;c=[]
        while raw[z:z+3]!="001":
            q=raw[z:z+3];assert q in ("010","011");z+=3;j=0
            while raw[z:z+3]=="100":j+=1;z+=3
            assert j and raw[z:z+3]=="101";z+=3;c.append((j-1,q=="010"))
        z+=3;parsed.append(c)
    assert F==parsed and raw[z:]=="1"
    suffix=list(range(t+1,top))
    def value(a):
        total=1
        for c in parsed:
            v=1
            for j,b in c:v=v*(1-(a[j] if b else 1-a[j]))%p
            total=total*(1-v)%p
        return total
    for x in itertools.product((0,1),repeat=n):
        count=0
        for w in itertools.product((0,1),repeat=m):
            a=dict(enumerate(x));a.update(dict(zip(range(t+1,t+1+m),w)))
            for j,op,xs in gates:
                a[j]=(a[xs[0]] if op=="copy" else 1-a[xs[0]] if op=="not" else int(all(a[i] for i in xs)) if op=="all" else int(any(a[i] for i in xs)))
            count+=a[out]
        nc=0
        for b in itertools.product((0,1),repeat=len(suffix)):
            a=dict(enumerate(x));a.update(dict(zip(suffix,b)))
            nc+=all(any(a[j]==s for j,s in c) for c in h)
            fibers+=1
        assert nc==count
        for tval in (0,1,2,3,65536):
            total=0
            for b in itertools.product((0,1),repeat=len(suffix)):
                a=dict(enumerate(x));a[t]=tval;a.update(dict(zip(suffix,b)));total+=value(a)
            assert total%p==(count*tval*(1-tval))%p
            if tval==2:assert (total*pow(-2,-1,p))%p==count
            contractions+=1
        prefixes+=1
print(f"64 actual raw families; {prefixes} Boolean prefixes; {fibers} suffix fiber checks; {contractions} exact t contractions; PASS")
