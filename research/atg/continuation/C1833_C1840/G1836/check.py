from itertools import product,combinations
from random import Random
from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("g1836raw",p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=Random(1836)
def evalC(v,G):
    v=list(v)
    for op,a,b in G:v.append((v[a]&v[b]) if op=='and' else (v[a]|v[b]))
    return v[-1]
def cut(M,G):
    B={i for i in range(M) if not evalC([int(j!=i) for j in range(M)],G)}
    def admiss(J):
        if not J:return 'empty'
        p=evalC([int(i not in J) for i in range(M)],G)
        n=set(J)<=B
        assert not (p and n)
        return 'P' if p else ('N' if n else None)
    return B,admiss
def comps(I,Q):
    lo=min(I);hi=max(I)
    q=[lo-1]+sorted(set(Q))+[hi+1]
    return [tuple(range(a+1,b)) for a,b in zip(q,q[1:]) if a+1<b]
def greedy(I,ok):
    Q=[];blocks=[];l=min(I);h=max(I)
    while l<=h:
        u=l;assert ok((l,))
        while u<h and ok(tuple(range(l,u+2))):u+=1
        blocks.append(tuple(range(l,u+1)))
        if u==h:break
        Q.append(u+1);l=u+2
    assert blocks==comps(I,Q)
    return Q
cases=optimal=heredity=support=negative=positive=0
for _ in range(750):
    M=rng.randint(2,10);G=[]
    for k in range(rng.randint(1,16)):
        a,b=[rng.randrange(M+k) for _ in range(2)]
        G.append((rng.choice(('and','or')),a,b))
    B,ok=cut(M,G);l=rng.randrange(M);h=rng.randrange(l,M);I=tuple(range(l,h+1))
    Q=greedy(I,ok);opt=min(len(s) for k in range(len(I)+1)
                          for s in combinations(I,k) if all(ok(J) for J in comps(I,s)))
    assert len(Q)==opt;optimal+=1
    for a in I:
        for b in range(a,h+1):
            J=tuple(range(a,b+1));v=ok(J)
            if v:
                for aa in J:
                    for bb in range(aa,b+1):
                        assert ok(tuple(range(aa,bb+1)))==v;heredity+=1
    for _ in range(10):
        S={i for i in range(M) if rng.randrange(2)}
        if evalC([int(i in S) for i in range(M)],G):
            assert len(Q)<=len(S&set(I));support+=1
    for J in comps(I,Q):
        positive+=int(ok(J)=='P');negative+=int(ok(J)=='N')
    cases+=1
# Toy actual U(x) iff x=1 with witness 1, V(x) iff x=0 with witness 0.
# H_i branch witness b=0 selects V(x_i), b=1 selects U(x_(i+1)).
def edge(x,y):
    C=[]
    if x==1:C.append(((0,1),))
    if y==0:C.append(((0,0),))
    # explicit marker-coordinate occurrence even in tautology
    C.append(((0,0),(0,1)))
    return P.encode(tuple(C))
def gate(z,a,b,op):
    if op=='and':return [((z,0),(a,1)),((z,0),(b,1)),((z,1),(a,0),(b,0))]
    return [((z,1),(a,0)),((z,1),(b,0)),((z,0),(a,1),(b,1))]
checks=lifts=negchecks=actualbits=endpoint=0
for trial in range(120):
    M=rng.randint(2,4);j=rng.randrange(M);xs=[int(i<=j) for i in range(M+1)]
    G=[]
    for k in range(rng.randint(1,3)):
        a,b=[rng.randrange(M+k) for _ in range(2)]
        G.append((rng.choice(('and','or')),a,b))
    # ensure nontrivial N examples, including long mandatory chains
    if trial%3==0:
        G=[];out=0
        for i in range(1,M):
            G.append(('and',out,i));out=M+len(G)-1
    B,ok=cut(M,G);a=rng.randrange(j+1);b=rng.randrange(j,M)
    I=tuple(range(a,b+1));Q=greedy(I,ok)
    if j in Q:continue
    J=next(J for J in comps(I,Q) if j in J);route=ok(J)
    H=[edge(xs[i],xs[i+1]) for i in range(M)]
    off=M+len(G);C=[]
    for i,h in enumerate(H):
        for cl in P.parse(h):C.append(((i,0),)+tuple((off+i+v,s) for v,s in cl))
    for k,(op,l,r) in enumerate(G):C.extend(gate(M+k,l,r,op))
    C.append(((off-1,1),));F=P.encode(tuple(C))
    if route=='P':
        mask=[int(i not in J) for i in range(M)];v=mask[:]
        for op,l,r in G:v.append((v[l]&v[r]) if op=='and' else (v[l]|v[r]))
        w=[int(i<j) for i in range(M)]
        assert all(P.verify(H[i],P.mark((w[i],))) for i in range(M) if mask[i])
        assert P.verify(F,P.mark(tuple(v+w)));lifts+=1
    else:
        assert set(J)<=B and xs[min(J)]==1 and xs[max(J)+1]==0
        if min(J)>0:
            assert P.verify(H[min(J)-1],P.mark((1,)));endpoint+=1
        if max(J)<M-1:
            assert P.verify(H[max(J)+1],P.mark((0,)));endpoint+=1
        # exhaustive raw assignments: no genuine actual F witness
        for w in product((0,1),repeat=off+M):
            assert not P.verify(F,P.mark(w));negchecks+=1
    actualbits+=len(F);checks+=1
print(f'{optimal} exact greedy/exhaustive optima; {heredity} hereditary controls; {support} support dominance checks; {positive} positive and {negative} negative blocks')
print(f'{checks} genuine pinned raw fixtures; {lifts} checked positive lifts; {negchecks} exhaustive negative raw assignments; {endpoint} actual exterior endpoint lifts; {actualbits} raw bits')
