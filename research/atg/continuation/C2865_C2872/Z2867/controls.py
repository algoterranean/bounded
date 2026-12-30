"""Finite regression controls for actual native gate-CNF rejecting seed theorem."""
import itertools, random
rng=random.Random(2867)
rows=0
for _ in range(100):
    n=rng.randint(1,4); gates=[]
    for i in range(n,n+rng.randint(1,4)):
        op=rng.choice(["const","copy","not","all","any"])
        xs = ([rng.randrange(2)] if op=="const" else
              [rng.randrange(i)] if op in {"copy","not"} else
              [rng.randrange(i) for _ in range(rng.randrange(4))])
        gates.append((op,xs))
    def row(y,g):
        op,x=g
        if op=="const": return [[(y,bool(x[0]))]]
        if op=="copy": return [[(y,False),(x[0],True)],[(y,True),(x[0],False)]]
        if op=="not": return [[(y,False),(x[0],False)],[(y,True),(x[0],True)]]
        if op=="all": return [[(y,False),(j,True)] for j in x]+[[(y,True)]+[(j,False) for j in x]]
        if op=="any": return [[(y,True),(j,False)] for j in x]+[[(y,False)]+[(j,True) for j in x]]
    N=n+len(gates); out=rng.randrange(N)
    f=[c for k,g in enumerate(gates,n) for c in row(k,g)]+[[(out,False)]]
    # Native Paper II tokens and raw parser roundtrip.
    raw="".join("000"+"".join(("010" if b else "011")+"100"*(i+1)+"101" for i,b in c)+"001" for c in f)+"1"
    z=0; parsed=[]
    while z<len(raw)-1:
        assert raw[z:z+3]=="000";z+=3;c=[]
        while raw[z:z+3]!="001":
            h=raw[z:z+3];assert h in ("010","011");z+=3;i=0
            while raw[z:z+3]=="100":i+=1;z+=3
            assert i and raw[z:z+3]=="101";z+=3;c.append((i-1,h=="010"))
        z+=3;parsed.append(c)
    assert z==len(raw)-1 and raw[z:]=="1" and parsed==f
    for a in itertools.product((False,True),repeat=N):
        ev=list(a[:n])
        for op,x in gates:
            v=(bool(x[0]) if op=="const" else ev[x[0]] if op=="copy" else not ev[x[0]] if op=="not" else
               all(ev[j] for j in x) if op=="all" else any(ev[j] for j in x))
            ev.append(v)
        sat=all(any(a[i]==b for i,b in c) for c in parsed)
        assert sat==(tuple(ev)==a and not ev[out])
        rows+=1
print(f"100 actual native gate-CNF encodings; {rows} total valuation/exact rejecting-seed/unique-extension checks; PASS")
