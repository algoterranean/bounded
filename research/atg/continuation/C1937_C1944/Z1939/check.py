"""Actual raw Boolean-fiber dependency closure, mixed-prime advice reconstruction.
No source metadata/synthetic gate oracle used by decoder. Finite oracle audits.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1921_C1928/Z1923/check.py'
ns={'__file__':str(p),'__name__':'z1923_support'}
exec(p.read_text().split('for n in (6,8,12,20,32,48):fixture')[0],ns)
a=ns['a'];extract=ns['extract'];affine=ns['affine'];forces=ns['forces'];schedule=ns['schedule']
rng=random.Random(1939)
S=dict(arbitrary_raw=0,rawbits=0,actual_words=0,fd_groups=0,fd_tables=0,
       strict_support=0,ordered_seed=0,affine_seed=0,greedy_seed=0,
       hidden_name_cases=0,interpolation_checks=0,actual_gate_words=0,
       invalid_rejected=0,control_circuits=0)
def deps(F,vs):
    loc={v:i for i,v in enumerate(vs)};groups={}
    for cl in a.parse(F):
        ids=tuple(sorted(i for i,b in cl))
        if not ids or len(ids)>4 or len(set(ids))!=len(ids):continue
        groups.setdefault(ids,[]).append(cl)
    FD=[]
    for ids,C in groups.items():
        U=[]
        for x in itertools.product((0,1),repeat=len(ids)):
            z=dict(zip(ids,x))
            if all(any(z[v]==b for v,b in cl) for cl in C):U.append(x)
        if not U:return None
        S['fd_groups']+=1
        for out in range(len(ids)):
            others=[j for j in range(len(ids)) if j!=out]
            for k in range(len(others)+1):
                for pred in itertools.combinations(others,k):
                    tab={};ok=True
                    for x in U:
                        key=tuple(x[j] for j in pred)
                        if key in tab and tab[key]!=x[out]:ok=False;break
                        tab[key]=x[out]
                    if ok:
                        # integral multilinear extension: on absent inputs
                        # choose zero; exact checked table used for recovery.
                        domain=list(itertools.product((0,1),repeat=k));coeff={}
                        for z in domain:
                            one=[j for j,b in enumerate(z) if b];c=0
                            for bits in itertools.product((0,1),repeat=len(one)):
                                v=[0]*k
                                for j,b in zip(one,bits):v[j]=b
                                c+=(-1)**(len(one)-sum(bits))*tab.get(tuple(v),0)
                            coeff[z]=c
                        for z,y in tab.items():
                            assert sum(c for mask,c in coeff.items() if all(not v or z[j] for j,v in enumerate(mask)))==y
                            S['interpolation_checks']+=1
                        FD.append((tuple(loc[ids[j]] for j in pred),loc[ids[out]],tab))
                        S['fd_tables']+=1
    return FD
def plan(sys,n,FD,order=None):
    known=set();steps=[];seed=[]
    if order is not None:
        # Syntactic DAG upper bound, choosing any genuine FD with all
        # predictors earlier in the selected order.
        for j in order:
            f=next((t for t in FD if t[1]==j and set(t[0])<=known),None)
            if f is None:seed.append(j);steps.append(('seed',j))
            else:steps.append(('fd',f))
            known.add(j)
        return seed,steps
    while len(known)<n:
        new=False
        for f in FD:
            pred,j,T=f
            if j not in known and set(pred)<=known:
                steps.append(('fd',f));known.add(j);new=True
        for p,(A,b) in sys.items():
            forced=sorted(forces(A,n,p,known)-known)
            if forced:steps.append(('lin',(p,forced)));known.update(forced);new=True
        if not new:
            j=min(set(range(n))-known);seed.append(j);steps.append(('seed',j));known.add(j)
    return seed,steps
def compile(F):
    vs,sys=extract(F)
    if sys is None:return None
    FD=deps(F,vs)
    if FD is None:return None
    n=len(vs);greedy=plan(sys,n,FD);named=plan(sys,n,FD,sorted(range(n),key=lambda j:vs[j]));occ=plan(sys,n,FD,list(range(n)))
    affseed,_=schedule(sys,n)
    return vs,sys,FD,min((greedy,named,occ),key=lambda q:len(q[0])),len(affseed),len(greedy[0]),len(named[0]),len(occ[0])
def decode(F,desc,advice):
    vs,sys,FD,(seed,steps),_,_,_,_=desc
    known={};guess=dict(zip(seed,advice))
    for ty,x in steps:
        if ty=='seed':known[x]=guess[x]
        elif ty=='fd':
            pred,j,tab=x;key=tuple(known[k] for k in pred)
            if key not in tab:return None
            known[j]=tab[key]
        else:
            p,idx=x;A,b=sys[p];ks=sorted(known);ext=[[int(j==i) for j in range(len(vs))] for i in ks]
            z=affine(A+ext,b+[known[i] for i in ks],len(vs),p)
            if z is None:return None
            v,K=z
            for i in idx:
                assert all(x[i]==0 for x in K)
                if v[i] not in (0,1):return None
                known[i]=v[i]
    assert len(known)==len(vs)
    w=[0]*a.width(a.parse(F))
    for i,v in enumerate(vs):w[v]=known[i]
    W=a.mark(w)
    return W if a.verify(F,W) else None
def audit(F,expect=None):
    desc=compile(F);S['rawbits']+=len(F)
    if expect is None:expect={a.mark(w) for w in itertools.product((0,1),repeat=a.width(a.parse(F))) if a.verify(F,a.mark(w))}
    if desc is None:assert not expect;return None
    seed=desc[3][0];got=set()
    for b in itertools.product((0,1),repeat=len(seed)):
        W=decode(F,desc,b)
        if W is None:S['invalid_rejected']+=1
        else:got.add(W)
    assert got==expect;S['actual_words']+=len(got)
    return desc
def clause(ids,accept):return tuple(tuple((i,1-b) for i,b in zip(ids,x)) for x in itertools.product((0,1),repeat=len(ids)) if not accept(x))
for _ in range(100):
    n=rng.randrange(1,6);C=[]
    for i in range(rng.randrange(2,12)):
        V=rng.sample(range(n),rng.randrange(1,min(4,n)+1));C.append(tuple((v,rng.randrange(2)) for v in V))
    C.extend(((i,0),(i,1)) for i in range(n))
    audit(a.encode(tuple(C)));S['arbitrary_raw']+=1
def circuit(g,N,permute):
    # Actual topologically generated Boolean gate definitions. Nonlinear
    # AND/OR truth tables affinely full over both primes; deterministic
    # fiber direction is strictly stronger. Random clause order, either
    # original topological numeric names or random renaming.
    ids=list(range(N))
    if permute:rng.shuffle(ids)
    gates=[];C=[]
    for j in range(g,N):
        x,y=rng.sample(range(j),2);kind=rng.choice(['and','or','xor'])
        fn=lambda a,b,k=kind: int((a and b) if k=='and' else ((a or b) if k=='or' else (a^b)))
        C.extend(clause((ids[x],ids[y],ids[j]),lambda z,fn=fn:z[2]==fn(z[0],z[1])))
        gates.append((x,y,fn))
    C.extend(((i,0),(i,1)) for i in ids)
    C.append(((ids[-1],1),))
    rng.shuffle(C);F=a.encode(tuple(C));expect=set()
    for inp in itertools.product((0,1),repeat=g):
        z=list(inp)
        for x,y,fn in gates:z.append(fn(z[x],z[y]))
        if not z[-1]:continue
        w=[0]*N
        for j,b in enumerate(z):w[ids[j]]=b
        W=a.mark(w);assert a.verify(F,W);expect.add(W)
    desc=audit(F,expect);assert desc is not None or not expect
    if desc:
        s=len(desc[3][0]);aa=desc[4]
        if not permute:assert s<=g
        S['ordered_seed']+=s;S['affine_seed']+=aa;S['greedy_seed']+=desc[5]
        S['strict_support']+=int(s<aa);S['hidden_name_cases']+=int(permute)
        S['actual_gate_words']+=len(expect)
    S['control_circuits']+=1
for N in (6,9,15,25,40):
    circuit(3,N,False)
for N in (6,9,12):
    circuit(3,N,True)
print(S)
