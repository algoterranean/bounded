"""G399 pure slot geometry controls, not a formal V0 proof or a native trace."""
import itertools,random,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf,parse,V
rng=random.Random(399)
P=(1,2,3);R=(1,2,4);s=14
def truth(C,x):return all(any(x[abs(l)-1]==int(l>0) for l in c) for c in C)
def shift(l):return (1 if l>0 else -1)*(abs(l)+6)
def three(clause):
    C=tuple(dict.fromkeys(map(shift,clause)))
    if any(-l in C for l in C):return []
    if len(C)==3:return [C]
    if len(C)==2:return [C+(5,),C+(-5,)]
    if len(C)==1:return [C+(a,b) for a,b in itertools.product((5,-5),(6,-6))]
    raise AssertionError("empty clause handled by contradictory units")
def structure(raw):
    n=len(raw);endinfo={};constraints={};cl=[];sign=None;name=0;prior=None
    for t in range(0,n,3):
        tk=int(raw[t:t+3],2)
        if tk==0:cl=[];prior=None
        elif tk in (2,3):sign=1 if tk==2 else -1;name=0
        elif tk==4:name+=1
        elif tk==5:
            lit=sign*name;y=n+1+t
            endinfo[y]=tuple(cl+[lit]);cl.append(lit)
            constraints[t]=[(-y,lit),(y,-lit)] if prior is None else [(-prior,y),(-lit,y),(prior,lit,-y)]
            prior=y
        elif tk==1:
            constraints[t]=[(prior,)] if prior is not None else [(1,),(-1,)]
    return endinfo,constraints
def reduce(raw):
    n=len(raw);M=2*n+8;B=3*(M+2)+2+s*(s+1)
    info,constraints=structure(raw)
    leading=[]
    for t in range(n):
        part=[c for c0 in constraints.get(t,[]) for c in three(c0)]
        assert len(part)<=16
        leading.extend(part+[P]*(16-len(part)))
    leading.append((1,2,M))
    out=[]
    for c in leading:
        assert len(c)==3 and len(set(map(abs,c)))==3
        c_len=2+sum(abs(l)+2 for l in c);g=B-c_len
        h=g%s;j=(g-h*(s+1))//s
        assert j>=0 and j*s+h*(s+1)==g
        slot=cnf([c])+cnf([P])*j+cnf([R])*h
        assert len(slot)==3*B
        out.append(slot)
    return ''.join(out),M,info,constraints
def extension(raw,w,M,info):
    m=len(w);base=[int(b) for b in w]+[0]*(M-6-m)
    for y,cl in info.items():base[y-1]=int(any(base[abs(l)-1]==int(l>0) for l in cl))
    return [1,0,0,0,0,0]+base
controls=0;rawchecks=0
for j in range(40):
    F=[tuple(rng.choice((-1,1))*rng.randrange(1,4) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,3))]
    raw=cnf(F);_,m=parse(raw);info,cs=structure(raw)
    # Exhaust supplied original/aux/helper valuations, verifying projection before irrelevant filler.
    active=list(range(1,m+1))+list(info)
    original={w for w in itertools.product((0,1),repeat=m) if truth(F,w)}
    recovered=set()
    for bits in itertools.product((0,1),repeat=len(active)):
        base=[0]*(2*len(raw)+2)
        for i,b in zip(active,bits):base[i-1]=b
        flat=[c for c0 in cs.values() for c in c0]
        if truth(flat,base):recovered.add(tuple(base[:m]))
        for a,b in itertools.product((0,1),repeat=2):
            x=[1,0,0,0,a,b]+base
            exact=[c for c0 in flat for c in three(c0)]
            assert truth(exact,x)==truth(flat,base)
    assert recovered==original
    # Full native raw control of fixed slots, exact-three shape and V extension.
    if j<10:
        rr,M,inf,_=reduce(raw)
        clauses,mm=parse(rr)
        assert mm==M and all(len(c)==3 and len(set(map(abs,c)))==3 for c in clauses)
        if original:
            w=next(iter(original));x=extension(raw,w,M,inf)
            assert V(rr,''.join(map(str,x)))
        rawchecks+=1
    controls+=1
# Local CircuitSAT certificate: gate truth equivalence through exact-three expansion.
for _ in range(200):
    u,v,z=(rng.randrange(2) for _ in range(3))
    C=[(-1,-2,3),(1,-3),(2,-3)]
    x=[u,v,z]
    assert truth(C,x)==(z==u*v)
    for a,b in itertools.product((0,1),repeat=2):
        assert truth([c for cc in C for c in three(cc)],[1,0,0,0,a,b]+x)==(z==u*v)
print(f"passed {controls} exhaustive graph/helper projections, {rawchecks} full padded native raw/V controls, 200 gate valuation controls")
