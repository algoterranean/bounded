"""Backdoor-to-Horn branch resolution compiler on actual raw signed clauses."""
from pathlib import Path
import importlib.util,sys,itertools,random,json
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1757proofkeys",p)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def raw(C):return A.encode(tuple(tuple((abs(l)-1,int(l>0)) for l in c) for c in C))
def signed(F):return [frozenset(i+1 if b else -(i+1) for i,b in c) for c in A.parse(F)]
def res_compile(F,B):
    C=signed(F);rows=list(C);proof=[];branches=0
    def add(i,j,l):
        assert l in rows[i] and -l in rows[j]
        rows.append((rows[i]-{l})|(rows[j]-{-l}));proof.append(["r",i,j,l]);return len(rows)-1
    def leaf(a):
        nonlocal branches
        branches+=1
        # Original row plus falsified assigned literals retained; never weaken.
        restrict=[]
        for i,c in enumerate(C):
            if any(abs(l) in a and a[abs(l)]==(l>0) for l in c):continue
            d=frozenset(l for l in c if abs(l) not in a)
            assert sum(l>0 for l in d)<=1
            restrict.append((i,d))
        units={}
        while True:
            progress=False
            for i,c in restrict:
                head=next((l for l in c if l>0),None)
                if head in units:continue
                if not all(-l in units for l in c if l<0):continue
                j=i
                for l in sorted(c):
                    if l<0:j=add(j,units[-l],l)
                assert frozenset(l for l in rows[j] if abs(l) not in a)==(frozenset() if head is None else frozenset((head,)))
                if head is None:
                    assert all(a[abs(l)]!=(l>0) for l in rows[j])
                    return j
                units[head]=j;progress=True
            if not progress:return None
    def recurse(i,a):
        if i==len(B):return leaf(a)
        x=B[i]
        l=recurse(i+1,dict(a)|{x:False})
        if l is None:return None
        if x not in rows[l]:return l
        r=recurse(i+1,dict(a)|{x:True})
        if r is None:return None
        if -x not in rows[r]:return r
        return add(l,r,x)
    r=recurse(0,{})
    if r is None:return None,branches
    assert not rows[r] and A.check_er(A.width(A.parse(F)),C,proof)
    return proof,branches
def horn_chain(n):return [(1,)]+[(-i,i+1) for i in range(1,n)]+[(-n,)]
# Every branch of b guard variables leaves an independent contradictory Horn chain.
def guarded(n,b):
    C=[];B=tuple(range(n+1,n+b+1))
    for a in itertools.product((False,True),repeat=b):
        guard=tuple(-x if bit else x for x,bit in zip(B,a))
        C.extend(guard+c for c in horn_chain(n))
    return C,B
tests=steps=branches=0
for n in (1,2,4,16,64,128):
    F=raw(horn_chain(n));p,t=res_compile(F,());assert p is not None
    assert len(p)==n
    tests+=1;steps+=len(p);branches+=t
for n in (2,4,8):
    for b in (1,2,3,4):
        C,B=guarded(n,b);F=raw(C);p,t=res_compile(F,B);assert p is not None
        assert len(p)<=2**b*(n+1)-1
        tests+=1;steps+=len(p);branches+=t
# Genuine satisfiable Horn residual must not return refutation.
assert res_compile(raw([(1,),(-1,2)]),())[0] is None
# Actual random UNSAT Horn examples + negative controls.
rng=random.Random(1757);satcases=unsatcases=0
for _ in range(100):
    C=[]
    for j in range(10):
        neg=tuple(-x for x in range(1,5) if rng.randrange(4)==0)
        head=() if rng.randrange(2)==0 else (rng.randrange(1,5),)
        C.append(neg+head)
    F=raw(C);sat=any(A.verify(F,A.mark(a)) for a in itertools.product((0,1),repeat=A.width(A.parse(F))))
    p,t=res_compile(F,())
    assert (p is None)==sat
    satcases+=int(sat);unsatcases+=int(not sat)
    if p is not None:steps+=len(p)
print(dict(fresh_structured_cases=tests,actual_resolution_steps=steps,structured_horn_leaves=branches,
           random_SAT=satcases,random_UNSAT=unsatcases,large_minimal_core_chain_width=128))
def onehot(CS):
    m=len(CS);off=m
    combined=[tuple(range(1,m+1))];proof=[];units=[];rows=[frozenset(combined[0])]
    # First build exact source guard clauses, remembering explicit row indices.
    maps=[]
    for i,C in enumerate(CS):
        w=max((abs(l) for c in C for l in c),default=0)
        def shift(l):return (abs(l)+off)*(1 if l>0 else -1)
        rmap=list(range(len(combined),len(combined)+len(C)))
        combined.extend(tuple([-i-1]+[shift(l) for l in c]) for c in C)
        maps.append((off,rmap));off+=w
    F=raw(combined);rows=signed(F)
    def add(i,j,l):
        assert l in rows[i] and -l in rows[j]
        rows.append((rows[i]-{l})|(rows[j]-{-l}));proof.append(["r",i,j,l]);return len(rows)-1
    for i,C in enumerate(CS):
        off,rmap=maps[i];P,_=res_compile(raw(C),())
        assert P is not None
        for _,j,k,l in P:
            rmap.append(add(rmap[j],rmap[k],(abs(l)+off)*(1 if l>0 else -1)))
        u=next(idx for idx in rmap if rows[idx]==frozenset((-i-1,)))
        units.append(u)
    j=0
    for i,u in enumerate(units):j=add(j,u,i+1)
    assert not rows[j] and A.check_er(A.width(A.parse(F)),signed(F),proof)
    return F,proof
more=0
for s in (1,2,8,32):
    F,p=onehot([horn_chain(4+(i%5)) for i in range(s)])
    assert len(p)==sum(4+(i%5) for i in range(s))+s
    more+=len(p)
print(dict(fresh_onehot_source_cases=4,onehot_resolution_steps=more,max_selectors=32))
