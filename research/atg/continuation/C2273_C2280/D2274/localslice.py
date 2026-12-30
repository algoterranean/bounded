"""Column-free public row tree repair with local projected point fibers."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C2257_C2264/D2258'))
from tree import Q,C,N,basis,dotcols,normalized,system,par,Node,balanced,makeRaw,affine_words
from itertools import product

def equations(cols,y,s):
    return [(sum(((c>>j)&1)<<i for i,c in enumerate(cols)),y>>j&1) for j in range(s)]
def bit_contrib(cols,x):
    return dotcols(cols,((x>>i)&1 for i in range(len(cols))))

def local_slice(Floc,R,y,r,E,e,extra,tapes,cap):
    """Exact affine false-flag-conditioned image; only known R,E and
    row state, no old column identity or old B equations."""
    n=len(R);eq=equations(R,y,r)+list(extra)
    S=system(n,eq)
    if S is None:return None,0,0
    u0,K,_=S
    z0=bit_contrib(E,u0)
    V=basis(bit_contrib(E,k) for k in K);a=len(V)
    if a>cap:return None,a,0
    seen=0
    for z in affine_words(z0,list(V.values())):
        seen+=1
        S1=system(n,eq+equations(E,z,e))
        assert S1 is not None
        u1,K1,_=S1
        for tape in tapes:
            x=u1
            for b,k in zip(tape,K1):
                if b:x^=k
            u=tuple(x>>i&1 for i in range(n))
            if Q.val(Floc,Q.mark(u)):
                assert bit_contrib(E,x)==z and all(par(a&x)==b for a,b in eq)
                return u,a,seen
    return None,a,seen

def repair(F,R,y,r,E,e,tree,tapes,cap=None,localcap=None):
    """No old B or global exposed point argument; public row tree only."""
    p=normalized(F)
    if p is None:return None,{}
    m,cs=p
    if (() in cs or len(R)!=m or len(E)!=m or sorted(tree.variables)!=list(range(m)) or
        r<0 or e<0 or y<0 or y.bit_length()>r or
        any(x<0 or x.bit_length()>r for x in R) or any(x<0 or x.bit_length()>e for x in E) or
        any(len(t)<m or any(v not in (0,1) for v in t) for t in tapes)):return None,{}
    if m==0:return (bytes(Q.mark(())) if not y else None),{}
    Npaid=len(F)+m*(r+e+1)+r+e
    paid=2*((Npaid+2).bit_length()-1)
    cap=paid if cap is None else min(cap,paid)
    localcap=paid if localcap is None else min(localcap,paid)
    G=system(m,equations(R,y,r))
    if G is None:return None,{}
    u0,K,_=G
    support=[{i for i,v in c} for c in cs]
    stats={'nodes':0,'leaves':0,'max_tree_budget':0,'max_local_dim':0,
           'leaf_states':0,'slices_tried':0,'overbudget_local':0,'merge_pairs':0}
    def project(x,v):return bit_contrib([R[i] for i in v],sum((x>>i&1)<<j for j,i in enumerate(v)))
    def walk(node):
        v=node.variables;S=set(v)
        if not S or len(v)!=len(S):return None
        B=basis(project(k,v) for k in K);j=len(B)
        cross=[i for i,c in enumerate(support) if c&S and c-S]
        inside=[i for i,c in enumerate(support) if c<=S]
        k=len(cross);stats['nodes']+=1
        stats['max_tree_budget']=max(stats['max_tree_budget'],j+k)
        if j+k>cap:return None
        ys=affine_words(project(u0,v),list(B.values()))
        reps={}
        if node.children is None:
            stats['leaves']+=1
            ix={i:j for j,i in enumerate(v)}
            inner=[tuple((ix[i],b) for i,b in cs[g]) for g in inside]
            for y0 in ys:
                for flags in product((0,1),repeat=k):
                    stats['leaf_states']+=1;units=[];clauses=list(inner)
                    for g,z in zip(cross,flags):
                        c=tuple((ix[i],b) for i,b in cs[g] if i in S)
                        if z:clauses.append(c)
                        else:units.extend((1<<i,1-b) for i,b in c)
                    Floc=makeRaw(len(v),clauses)
                    u,a,seen=local_slice(Floc,[R[i] for i in v],y0,r,[E[i] for i in v],e,units,tapes,localcap)
                    stats['max_local_dim']=max(stats['max_local_dim'],a)
                    stats['slices_tried']+=seen
                    stats['overbudget_local']+=int(a>localcap)
                    if u is not None:
                        U=dict(zip(v,u))
                        assert all(any(U[i]==b for i,b in cs[g]) for g in inside)
                        assert tuple(int(any(U[i]==b for i,b in cs[g] if i in S)) for g in cross)==flags
                        reps[(y0,flags)]=u
        else:
            if len(node.children)!=2:return None
            a,b=node.children
            if not a.variables or not b.variables or set(a.variables)&set(b.variables) or a.variables+b.variables!=v:return None
            A=set(a.variables);D=set(b.variables)
            pp,qq=walk(a),walk(b)
            if pp is None or qq is None:return None
            pc,P=pp;qc,Qr=qq
            new=[g for g in inside if support[g]&A and support[g]&D]
            yset=set(ys)
            for (yl,zl),l in P.items():
                for (yr,zr),r0 in Qr.items():
                    stats['merge_pairs']+=1
                    yy=yl^yr
                    if yy not in yset:continue
                    dl,dr=dict(zip(pc,zl)),dict(zip(qc,zr))
                    if not all(dl[g] or dr[g] for g in new):continue
                    z=tuple(int(dl.get(g,0) or dr.get(g,0)) for g in cross)
                    reps.setdefault((yy,z),l+r0)
        assert len(reps)<=2**(j+k)
        return cross,reps
    out=walk(tree)
    if out is None:return None,stats
    crossing,reps=out
    assert not crossing
    u=reps.get((y,()))
    if u is None:return None,stats
    w=[0]*m
    for i,v in zip(tree.variables,u):w[i]=v
    assert Q.val(F,Q.mark(w)) and dotcols(R,w)==y
    return bytes(Q.mark(w)),stats
