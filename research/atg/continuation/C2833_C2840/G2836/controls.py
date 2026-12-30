"""Addressed mixed Tseitin: raw CNF, coherent zero-exposed paths, explicit sparse PC."""
from pathlib import Path
import itertools
P=Path(__file__).resolve().parents[2]/'C2817_C2824/G2820/controls.py'
ns={'__file__':str(P)}
s=P.read_text()
exec(s.split('G2=graph2(3,2)')[0],ns)
exec(s[s.index('# Exact PC certificate'):s.index('# Branch s=0')],ns)
raw,norm,restrict,V,PC,canon=(ns[x] for x in ('raw','norm','restrict','V','PC','canon'))
def parity(a):return sum(a)%2
def setup(k,n):
    sel=tuple(range(1,k+1));E=[(i,(i+1)%n) for i in range(n)]
    E2={e:k+1+i for i,e in enumerate(E)}
    arcs=[e for x,y in E for e in ((x,y),(y,x))]
    E3={(e,r):k+1+n+3*i+r for i,e in enumerate(arcs) for r in range(3)}
    allss=list(itertools.product((0,1),repeat=k))
    def addr(a):return sum(b<<i for i,b in enumerate(a))%n
    def charge(p,a,v):return int(addr(a)==v and p==2+parity(a))
    def guard(C,p,v,target,a):
        if a is not None:return [C] if target!=charge(p,a,v) else []
        match=[tuple(q if b else -q for q,b in zip(sel,ss)) for ss in allss if charge(p,ss,v)]
        if target==0: return [tuple(-i for i in m)+C for m in match]
        # invalid charge-zero when target=1: OR of positive equality terms, each AND of matches.
        return [tuple(prod)+C for prod in itertools.product(*match)] if match else [C]
    # target is actual local tuple sum; invalid if target != charge.
    # For target=0 need only charge1 at one allowed address -> mismatch clauses.
    # For target=1 invalid on all other addresses -> distributed positive equality.
    def make2(edges,vertices,a=None):
        rows=[];blocks=[]
        for v in vertices:
            scope=[E2[e] for e in edges if v in e]; cs=[]
            for bits in itertools.product((0,1),repeat=len(scope)):
                C=tuple(-q if b else q for q,b in zip(scope,bits))
                cs+=guard(C,2,v,parity(bits),a)
            rows+=cs;blocks.append((v,scope,cs))
        return norm(rows),blocks
    def make3(edges,vertices,a=None):
        arcs=[e for x,y in edges for e in ((x,y),(y,x))];rows=[];ds={};verts=[];pairs=[]
        for e in arcs:
            vv=[E3[e,r] for r in range(3)]
            ds[e]=[tuple(vv)]+[(-u,-w) for u,w in itertools.combinations(vv,2)];rows+=ds[e]
        for e in edges:
            rev=e[::-1];C=[(-E3[e,z],-E3[rev,u]) for z in range(3) for u in range(3) if (z+u)%3]
            rows+=C;pairs.append((e,C+ds[e]+ds[rev]))
        for v in vertices:
            out=[e for e in arcs if e[0]==v];cs=[]
            for rr in itertools.product(range(3),repeat=len(out)):
                C=tuple(-E3[e,r] for e,r in zip(out,rr));t=sum(rr)%3
                if t==2:cs.append(C)
                else:cs+=guard(C,3,v,t,a)
            rows+=cs;verts.append((v,out,cs+[c for e in out for c in ds[e]]))
        return norm(rows),verts,pairs
    def zero(p,e):
        if p==2:return {E2[e]:0}
        return {E3[a,r]:int(r==0) for a in (e,e[::-1]) for r in range(3)}
    return locals()
def test(k,n):
    obj=setup(k,n)
    sel,E,E2,E3,allss,addr,charge,make2,make3,zero=[obj[z] for z in ('sel','E','E2','E3','allss','addr','charge','make2','make3','zero')]
    F2=make2(E,range(n))[0];F3=make3(E,range(n))[0];F=norm(F2+F3)
    actualvars={abs(i) for c in F for i in c}
    assert actualvars==set(range(1,k+7*n+1))
    for a in allss:
        a0=dict(zip(sel,a));p=2+parity(a)
        expected=norm(make2(E,range(n),a)[0]+make3(E,range(n),a)[0])
        assert raw(restrict(F,a0))==raw(expected)
        inactive=5-p
        z={**a0,**{i:v for e in E for i,v in zero(inactive,e).items()}}
        Fi=F2 if inactive==2 else F3
        assert V.val(raw(Fi),V.mark(tuple(z.get(i,0) for i in range(1,max(abs(i) for c in Fi for i in c)+1))))
        pc=PC(restrict(F,a0),p);prev=None
        if p==2:
            for v,scope,cs in make2(E,range(n),a)[1]:
                t=pc.derive(scope,{i:1 for i in scope},charge(p,a,v),cs)
                prev=t if prev is None else pc.lin(prev,t)
        else:
            _,verts,pairs=make3(E,range(n),a)
            for v,out,cs in verts:
                scope=[E3[e,r] for e in out for r in range(3)];coef={E3[e,r]:r for e in out for r in range(3)}
                t=pc.derive(scope,coef,charge(p,a,v),cs);prev=t if prev is None else pc.lin(prev,t)
            for e,cs in pairs:
                scope=[E3[b,r] for b in (e,e[::-1]) for r in range(3)];coef={E3[b,r]:r for b in (e,e[::-1]) for r in range(3)}
                t=pc.derive(scope,coef,0,cs);prev=pc.lin(prev,t,1,-1)
            prev=pc.lin(prev,prev,2,0)
        print('address leaf',k,a,addr(a),p,pc.verify())
    # Exhaust distinct query subsets and selector answers, both opposite-field choices.
    # Private path answers use residue zero. Count only distinct exposed edges per copy.
    lookup={i:(p,e) for p in (2,3) for e in E for i in zero(p,e)}
    cnt=damaged=0
    for depth in range(k):
        for queried in itertools.combinations(sorted(actualvars),depth):
            qs=[i for i in queried if i in sel]; qp=[i for i in queried if i not in sel]
            for response in itertools.product((0,1),repeat=len(qs)):
                d=dict(zip(qs,response))
                for p in (2,3):
                    active_edges={lookup[i][1] for i in qp if lookup[i][0]==p}
                    rem=[e for e in E if e not in active_edges]
                    comps=[];unseen=set(range(n))
                    while unseen:
                        seen={min(unseen)};todo=list(seen)
                        for v in todo:
                            for e in rem:
                                if v in e:
                                    u=e[1] if e[0]==v else e[0]
                                    if u not in seen:seen.add(u);todo.append(u)
                        comps.append(seen);unseen-=seen
                    giant=max(comps,key=len)
                    # Our finite C4 cycle can split in two halves on two deletions;
                    # choose a largest compatible component, rather than claiming
                    # its expansion meets asymptotic multiedge h>=b+1 hypothesis.
                    poss=[a for a in allss if 2+parity(a)==p and all(a[i-1]==v for i,v in d.items())]
                    compatible=[(a,C) for a in poss for C in comps if addr(a) in C]
                    a,K=max(compatible,key=lambda ac:len(ac[1]))
                    assert len(K)>=len(giant) or len(giant)<=n//2
                    fix=dict(zip(sel,a))
                    for q in qp:fix[q]=zero(*lookup[q])[q]
                    for e in E:fix.update(zero(5-p,e))
                    for e in E:
                        if e in active_edges or not set(e)<=K:fix.update(zero(p,e))
                    actual=restrict(F,fix); remain=[e for e in rem if set(e)<=K]
                    expect=make2(remain,sorted(K),a)[0] if p==2 else make3(remain,sorted(K),a)[0]
                    assert raw(actual)==raw(expect)
                    cnt+=1;damaged+=bool(active_edges)
    print('address',k,'n',n,'raw length',len(raw(F)), 'vars',len(actualvars),'branches',len(allss),'path restrictions',cnt,'damaged',damaged)
test(2,4)
test(3,4)
# Exact finite pruning: K12 plus pendant with two distinct parallel edges.
# h=2 is checked on *every* cut, not sampled; delete either/both pendant edges.
n=13;H=1;h=2*H
E=list(itertools.combinations(range(n-1),2))+[(n-1,0),(n-1,0)]
W=set(range(n))
def smallsets(W):
    return (set(a) for i in range(1,len(W)//2+1) for a in itertools.combinations(sorted(W),i))
def boundary(E,A,W):
    return sum(u in W and v in W and ((u in A)!=(v in A)) for u,v in E)
assert all(boundary(E,A,W)>=h*len(A) for A in smallsets(W))
for deleted in ([],[0],[len(E)-1],[len(E)-1,len(E)-2],[0,1],[0,len(E)-1]):
    e=len(deleted);assert h*n>10*e
    E1=[edge for i,edge in enumerate(E) if i not in deleted]
    core=set(W);removed=set()
    while True:
        S=next((A for A in smallsets(core) if boundary(E1,A,core)<H*len(A)),None)
        if S is None:break
        core-=S;removed|=S
        assert boundary(E,removed,W)<=e+H*len(removed)
        assert H*len(removed)<=e and len(core)>n/2
    assert all(boundary(E1,A,core)>=H*len(A) for A in smallsets(core))
    print('exact pruning',deleted,'removed',sorted(removed),'core',len(core))
