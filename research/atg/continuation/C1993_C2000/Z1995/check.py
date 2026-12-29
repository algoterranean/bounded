"""Actual root-separated ordered proof-conditioned affine search and Early bounds."""
from pathlib import Path
import random,itertools,heapq
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1985_C1992/Z1987/check.py'
ns={'__file__':str(p),'__name__':'z1987_support'}
exec(p.read_text().rsplit('for _ in range(100):',1)[0],ns)
a=ns['a'];make=ns['make'];analyze=ns['analyze'];restrict=ns['restrict'];affine_intersect=ns['affine_intersect'];basis=ns['basis'];raw_eval=ns['raw_eval'];dot=ns['dot'];rng=random.Random(1995)
S=dict(cases=0,exhaustive_min=0,early_tests=0,early_success=0,early_no=0,
       visited=0,split_checks=0,depth_checks=0,affine_min_checks=0,
       root_lifts=0,high_index_one_cell=0,innovation_overlap=0,
       priority_unknown=0,acceptance_circuit=0)
def root_proj(o,B,n):
    mask=(1<<n)-1
    return o&mask,basis(v&mask for v in B)
def minimum(o,B):
    # Canonical GF2 echelon basis indexed by highest pivot. Clearing each
    # high pivot greedily minimizes numeric binary word.
    for v in reversed(B):
        if o>>(v.bit_length()-1)&1:o^=v
    return o
def contains(o,B,x):
    r=o^x
    for u in reversed(B):
        if r>>(u.bit_length()-1)&1:r^=u
    return r==0
def root_branch(o,B,factor,N):
    forms,allowed,typ=factor
    if typ=='gate':
        lin,org=restrict(o,B,forms,N)
        # Earliest unresolved gate, all earlier gates already universal.
        for row,c in zip(lin[:2],org[:2]):
            if row:
                A=affine_intersect(o,B,[row],[c]);B0=affine_intersect(o,B,[row],[c^1])
                assert A and B0
                return A,B0
        raise AssertionError('both operands constant but no hull contraction')
    mode,data=analyze(o,B,factor,N);assert mode=='branch'
    return data
def priority(n,gates,outs,F,limit=None,budget=None,full=False,test_small=False):
    N,fac=make(n,gates,outs,F,True)
    heap=[];ser=0;vis=0;depth_max=0;finished=[];layer={}
    def push(o,B,dep):
        nonlocal ser
        x,V=root_proj(o,B,n);q=minimum(x,V)
        heapq.heappush(heap,(q,ser,o,B,dep));ser+=1
    push(0,tuple(1<<i for i in range(N)),0)
    while heap:
        q,_,o,B,dep=heapq.heappop(heap)
        if limit is not None and q>=limit:break
        vis+=1;S['visited']+=1;depth_max=max(depth_max,dep)
        assert dep<=n
        if budget is not None and vis>budget:
            S['priority_unknown']+=1;return None,None,vis,depth_max
        x,V=root_proj(o,B,n)
        if test_small:
            rs={i for i in range(1<<n) if contains(x,V,i)}
            assert rs and min(rs)==q
            before=layer.setdefault(dep,set());assert not before.intersection(rs);before.update(rs)
            S['affine_min_checks']+=1
        while True:
            chosen=None;changed=False;dead=False
            # All affine constraints propagated to fixed point first.
            # Factor ordering is actual AND gate order, then actual raw clauses.
            for factor in fac:
                mode,data=analyze(o,B,factor,N)
                if mode=='dead':dead=True;break
                if mode=='shrink':
                    o,B=data;changed=True;break
                if mode=='branch' and chosen is None:chosen=factor
            if dead:break
            if changed:continue
            # Contraction may raise the lower bound; requeue before settling
            # or splitting so a lower-priority sibling can precede it.
            x,V=root_proj(o,B,n);q1=minimum(x,V)
            assert q1>=q
            if q1>q:
                # Requeue contracted cell at same branch depth, no future
                # rank overlap claim with its own earlier ancestor.
                push(o,B,dep)
                # The finite test's layer tracks popped UNCONTRACTED roots;
                # remove this cell's current subset to permit same-lineage requeue.
                if test_small:
                    layer[dep].difference_update(i for i in range(1<<n) if contains(x,V,i))
                break
            if chosen is not None:
                A,B0=root_branch(o,B,chosen,N)
                P=root_proj(o,B,n);L=root_proj(*A,n);R=root_proj(*B0,n)
                # Both split children genuinely halve root projection.
                assert len(L[1])==len(R[1])==len(P[1])-1
                if test_small:
                    l={i for i in range(1<<n) if contains(*L,i)}
                    r={i for i in range(1<<n) if contains(*R,i)}
                    old={i for i in range(1<<n) if contains(*P,i)}
                    assert not l&r and l|r==old
                S['split_checks']+=1
                push(*A,dep+1);push(*B0,dep+1);break
            # All factors hold universally. Root projection injective.
            assert len(V)==len(B)
            W=a.mark(raw_eval(n,gates,outs,q));assert a.verify(F,W);S['root_lifts']+=1
            finished.append((q,W))
            if not full:return True,finished,vis,depth_max
            break
    return bool(finished),finished,vis,depth_max
for _ in range(110):
    n=rng.randrange(2,7);g=[];m=n
    for j in range(rng.randrange(1,10)):
        g.append((rng.choice(('xor','and','not')),rng.randrange(m),rng.randrange(m)));m+=1
    outs=tuple(rng.randrange(m) for _ in range(2*n))
    C=[]
    for _ in range(rng.randrange(1,7)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(2*n),rng.randrange(1,4))))
    C.append(((2*n-1,0),(2*n-1,1)));F=a.encode(tuple(C))
    good=[x for x in range(1<<n) if a.verify(F,a.mark(raw_eval(n,g,outs,x)))]
    ok,c,v,dep=priority(n,g,outs,F,test_small=True);assert bool(good)==ok
    if ok:assert c[0][0]==min(good)
    S['exhaustive_min']+=1;S['depth_checks']+=1
    for L in (1,rng.randrange(1,1<<n),1<<n):
        ok,c,v,dep=priority(n,g,outs,F,L,test_small=True)
        low=[x for x in good if x<L]
        assert ok==bool(low)
        if low:assert c[0][0]==min(low);S['early_success']+=1
        else:S['early_no']+=1
        # q strictly increases on each same-depth requeue and root
        # projection sets are disjoint across other same-depth lineages.
        assert v<=L*(n+1);S['early_tests']+=1
    S['cases']+=1
# Large high-index root, all bits forced via real proof-conditioned gates.
n=40;g=[('and',i,i+1) for i in range(0,n,2)]
outs=tuple(range(n))+tuple(range(n,n+20));C=[]
for j in range(20):
    v=n+j;u=2*((j+1)%20)
    C.extend((((v,1),(u,0)),((v,1),(u,1))))
C.append(((len(outs)-1,0),(len(outs)-1,1)))
F=a.encode(tuple(C))
ok,c,v,dep=priority(n,g,outs,F,limit=None,budget=2)
assert ok and v==2 and dep==0 and c[0][0]==(1<<n)-1
ok,c,v,dep=priority(n,g,outs,F,limit=1<<20,budget=2)
assert not ok and v==1
S['high_index_one_cell']+=1
# Arbitrary branching on actual unconstrained innovation gives overlapping
# root projections; deterministic gate chronology is necessary.
o=0;B=(1,2,4);A=affine_intersect(o,B,[4],[0]);B0=affine_intersect(o,B,[4],[1])
assert root_proj(*A,2)==root_proj(*B0,2);S['innovation_overlap']+=1
# Actual acceptance circuit for tagged marked SAT witness OR a specific
# checked negative unit-pair resolution receipt. This is a concrete
# verifier branch, not an arbitrary coNP verifier assumption.
def acceptance_case(F,n=5):
    C=a.parse(F);w=a.width(C);g=[]
    # root bits: tag, w payload bits, then two binary clause indices.
    # Circuit operations on actual root bits (identity decoder here).
    def gate(op,i,j=0):
        k=n+len(g);g.append((op,i,j));return k
    z=gate('xor',0,0);one=gate('not',z)
    def AND(i,j):return gate('and',i,j)
    def NOT(i):return gate('not',i)
    def OR(i,j):return NOT(AND(NOT(i),NOT(j)))
    def literal(v,b):return v if b else NOT(v)
    sat=one
    for cl in C:
        b=z
        for v,s in cl:b=OR(b,literal(1+v,s))
        sat=AND(sat,b)
    # 2-bit literal clause ids. Any pair of genuine complementary
    # actual singletons may be supplied; the actual checker tests ids.
    neg=z
    for i,P in enumerate(C):
        for j,Q in enumerate(C):
            if len(P)==len(Q)==1 and P[0]==(Q[0][0],Q[0][1]^1):
                test=one
                for b in range(2):
                    test=AND(test,literal(1+w+b,(i>>b)&1))
                    test=AND(test,literal(1+w+2+b,(j>>b)&1))
                neg=OR(neg,test)
    accept=OR(AND(NOT(0),sat),AND(0,neg))
    raw=a.encode((((0,1),),));out=(accept,)
    ok,cs,v,dep=priority(n,g,out,raw,test_small=True);assert ok
    x=cs[0][0];tag=x&1
    if not tag:
        W=a.mark(tuple((x>>(1+i))&1 for i in range(w)));assert a.verify(F,W)
    else:
        i=(x>>(1+w))&3;j=(x>>(3+w))&3
        assert 0<=i<len(C) and 0<=j<len(C) and len(C[i])==len(C[j])==1
        assert C[i][0]==(C[j][0][0],C[j][0][1]^1)
    # Independent actual checker enumeration validates the minimum.
    def check(x):
        if not (x&1):return a.verify(F,a.mark(tuple((x>>(1+i))&1 for i in range(w))))
        i=(x>>(1+w))&3;j=(x>>(3+w))&3
        return 0<=i<len(C) and 0<=j<len(C) and len(C[i])==len(C[j])==1 and C[i][0]==(C[j][0][0],C[j][0][1]^1)
    assert x==min(i for i in range(1<<n) if check(i))
    for i in range(1<<n):assert bool(raw_eval(n,g,out,i)[0])==check(i)
    S['acceptance_circuit']+=1
for C in ((((0,1),),),(((0,1),),((0,0),))):
    acceptance_case(a.encode(C),6)
print(S)
