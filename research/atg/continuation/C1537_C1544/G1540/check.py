from itertools import product
from random import Random
from math import prod
R=Random(1540);c=[0,0,0,0,0]
def raw(f):
    z=[]
    for cl in f:
        z.extend((0,0,0))
        for j,p in cl:z.extend((0,1,0 if p else 1)+(1,0,0)*(j+1)+(1,0,1))
        z.extend((0,0,1))
    return tuple(z+[1])
def parse_raw(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;cl=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;cl.append((j-1,p))
        i+=3;f.append(cl)
    return f
def val(f,x):return all(any(x[j]==p for j,p in cl) for cl in f)
def propagate(n,edges,seeds,vals,checks):
    d=dict(zip(seeds,vals))
    while True:
        last=len(d)
        for v,args,T in edges:
            if all(a in d for a in args):
                z=T[tuple(d[a] for a in args)]
                if z is None or (v in d and d[v]!=z):return None
                d[v]=z
        if len(d)==last:break
    if len(d)!=n:return None
    if any(tuple(d[i] for i in a) not in S for a,S in checks):return None
    return tuple(d[i] for i in range(n))
def valid(x,edges,checks):
    return all(T[tuple(x[a] for a in args)]==x[v] for v,args,T in edges) and all(tuple(x[i] for i in a) in S for a,S in checks)
def exclude(bits,assignment):
    return [(i,1-v) for i,v in zip(bits,assignment)]
for _ in range(150):
    n=R.randrange(3,7);k=3;seeds=[0,1]
    edges=[]
    for v in range(2,n):
        args=(R.randrange(v),) if R.randrange(2) else (R.randrange(v),R.randrange(v))
        T={a:R.choice((0,1,2,None)) for a in product(range(k),repeat=len(args))}
        edges.append((v,args,T))
    # add a cyclic check/edge, possibly noninjective
    if R.randrange(2):edges.append((0,(n-1,),{(i,):R.randrange(k) for i in range(k)}))
    checks=[]
    for _ in range(2):
        a=(R.randrange(n),R.randrange(n))
        S={b for b in product(range(k),repeat=2) if R.randrange(2)}
        checks.append((a,S))
    brute=[x for x in product(range(k),repeat=n) if valid(x,edges,checks)]
    got=[z for seed in product(range(k),repeat=len(seeds)) if (z:=propagate(n,edges,seeds,seed,checks)) is not None]
    assert sorted(brute)==sorted(got);c[0]+=1
    # exact control table across seed bits, invalid palette value3 rejected
    for b in product((0,1),repeat=4):
        seeds2=(2*b[0]+b[1],2*b[2]+b[3])
        w=propagate(n,edges,seeds,seeds2,checks) if max(seeds2)<k else None
        assert bool(w is not None)==any(x[:2]==seeds2 for x in brute);c[1]+=1
    # raw palette slot compiler for small instances: label bits + actual slot word bits.
    words=[(0,1),(1,0),(1,1)]
    F=[]
    for v in range(n):
        label=[4*v,4*v+1];word=[4*v+2,4*v+3]
        F.append(exclude(label,(1,1)))
        for i,w in enumerate(words):
            tag=(i//2,i%2)
            F += [exclude(label,tag)+[(j,b)] for j,b in zip(word,w)]
    for v,args,T in edges:
        for ins in product(range(k),repeat=len(args)):
            z=T[ins];guard=[]
            for a,x in zip(args,ins):guard+=exclude([4*a,4*a+1],(x//2,x%2))
            if z is None:F.append(guard)
            else:F += [guard+[(4*v,z//2)],guard+[(4*v+1,z%2)]]
    for args,S in checks:
        for x in product(range(k),repeat=len(args)):
            if x not in S:
                F.append(sum((exclude([4*a,4*a+1],(i//2,i%2)) for a,i in zip(args,x)),[]))
    assert parse_raw(raw(F))==F
    for x in product(range(k),repeat=n):
        a=sum(([i//2,i%2,*words[i]] for i in x),[])
        assert val(F,a)==valid(x,edges,checks);c[2]+=1
# Fixed observer truth table normal form: arbitrary dynamic circuits with fixed primitive outputs.
for _ in range(120):
    t=3
    G=[('in',i) for i in range(t)]
    for j in range(t,100):
        G.append((R.choice(('and','or','xor')),(R.randrange(j),R.randrange(j))))
    def ev(x):
        z=[]
        for kind,arg in G:
            if kind=='in':z.append(x[arg])
            else:
                a,b=map(z.__getitem__,arg);z.append((a&b) if kind=='and' else (a|b) if kind=='or' else (a^b))
        return z[-1]
    table=[x for x in product((0,1),repeat=t) if ev(x)]
    for b in product((0,1),repeat=5):
        obs=(b[0]^b[2],b[1]&b[4],b[0]|b[3])
        s=sum(prod(x if v else 1-x for x,v in zip(obs,pat)) for pat in table)
        assert s==ev(obs);c[3]+=1
# Actual paired arithmetic identity after finite observer composition.
# Exhaustive finite contractions test the exact modular conditioning invariant; no claim actual high-rank transfer.
for _ in range(80):
    zs=list(product((0,1),repeat=2));bs=list(product((0,1),repeat=4))
    weights={(z,b):R.randrange(-5,6) for z,b in product(zs,bs)}
    table={v:R.randrange(2) for v in product((0,1),repeat=3)}
    def obs(b):return b[0]^b[1],b[2]&b[3],b[0]|b[3]
    def f(z,b):return weights[z,b]*table[obs(b)]
    S={z:sum(f(z,b) for b in bs) for z in zs}
    Q=sum(s*s for s in S.values());M=2**(2+2*(4+3)+1);assert Q<M
    words=[(z+b+bp,f(z,b)*f(z,bp)) for z,b,bp in product(zs,bs,bs)]
    assert sum(v for _,v in words)%M==Q
    if Q:
        prefix=()
        while len(prefix)<10:
            v=[sum(w for x,w in words if x[:len(prefix)+1]==prefix+(e,))%M for e in (0,1)]
            assert (sum(v)%M)!=0
            prefix+=(next(e for e,y in enumerate(v) if y),)
        z=prefix[:2];b=prefix[2:6];bp=prefix[6:]
        assert f(z,b)*f(z,bp)%M and table[obs(b)]
        c[4]+=1
print('functional seed sections, exact seed tables, actual palette raw assignments, fixed observer truth identities, paired signed extraction:',*c)
