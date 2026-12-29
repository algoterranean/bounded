"""Actual raw clause-syndrome binary tree state repair; local samplers."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C2249_C2256/D2250'))
from hybrid import Q,C,basis,normalized,dotcols,system,par
from dataclasses import dataclass
from itertools import product
N=Q.N

@dataclass
class Node:
    variables: tuple
    children: object=None

def balanced(leaves):
    if len(leaves)==1:return Node(tuple(leaves[0]))
    a=balanced(leaves[:len(leaves)//2]);b=balanced(leaves[len(leaves)//2:])
    return Node(a.variables+b.variables,(a,b))

def affine_words(v0,vs):
    ys=[v0]
    for v in basis(vs).values():ys += [y^v for y in ys]
    return ys

def makeRaw(m,cs):
    return bytes(Q.mark(N.encode_formula(tuple(cs)+tuple(((i,0),(i,1)) for i in range(m)))))

def solve_leaves(F,cols,target,s,tree,tapes,cap=None):
    """Fixed explicit paid matrix/partition/tapes only. No hidden source plan."""
    parsed=normalized(F)
    if parsed is None:return None,{}
    m,cs=parsed
    if (len(cols)!=m or s<0 or target<0 or target.bit_length()>s or
        any(x<0 or x.bit_length()>s for x in cols) or
        any(len(t)<m for t in tapes)):
        return None,{}
    if () in cs:return None,{'negative_empty_clause':1}
    if m==0:return (bytes(Q.mark(())) if not target else None),{}
    if sorted(tree.variables)!=list(range(m)):return None,{}
    # Fixed exterior cap. All words/trees explicit or FP from source.
    Npaid=len(F)+m*(s+1)+s
    paid=2*((Npaid+2).bit_length()-1)
    cap=paid if cap is None else min(cap,paid)
    global_eq=[(sum(((c>>j)&1)<<i for i,c in enumerate(cols)),target>>j&1) for j in range(s)]
    full=system(m,global_eq)
    if full is None:return None,{'inconsistent':1}
    u0,K,_=full
    support=[{i for i,v in c} for c in cs]
    stats={'nodes':0,'leaves':0,'max_budget':0,'max_j':0,'max_k':0,'leaf_states':0,
           'leaf_successes':0,'pairs':0,'unknown':False}
    def projected(x,vs):
        y=0
        for i in vs:
            if x>>i&1:y^=cols[i]
        return y
    def walk(node):
        V=set(node.variables);v=node.variables
        if len(V)!=len(v) or not V:return None
        # Global affine image projection provides exact possible syndrome y
        # for this block, without enumerating global witness assignments.
        y0=projected(u0,v)
        B=basis(projected(k,v) for k in K);j=len(B)
        crossing=[i for i,P in enumerate(support) if P&V and P-V]
        inside=[i for i,P in enumerate(support) if P<=V]
        k=len(crossing);stats['max_budget']=max(stats['max_budget'],j+k)
        stats['max_j']=max(stats['max_j'],j);stats['max_k']=max(stats['max_k'],k)
        stats['nodes']+=1
        if j+k>cap:stats['unknown']=True;return None
        ys=affine_words(y0,list(B.values()))
        assert len(ys)==2**j
        reps={}
        if node.children is None:
            stats['leaves']+=1
            ix={i:t for t,i in enumerate(v)};n=len(v)
            base=[tuple((ix[i],a) for i,a in cs[g]) for g in inside]
            for y in ys:
                eq0=[(sum(((cols[i]>>a)&1)<<t for t,i in enumerate(v)),y>>a&1) for a in range(s)]
                for z in product((0,1),repeat=k):
                    stats['leaf_states']+=1;eq=list(eq0);clauses=list(base)
                    for g,h in zip(crossing,z):
                        part=tuple((ix[i],a) for i,a in cs[g] if i in V)
                        if h:clauses.append(part)
                        else:eq.extend((1<<i,1-a) for i,a in part)
                    sol=system(n,eq)
                    if sol is None:continue
                    a,Kloc,_=sol;Floc=makeRaw(n,clauses)
                    for tape in tapes:
                        w=a
                        for bit,d in zip(tape,Kloc):
                            if bit:w^=d
                        u=tuple(w>>i&1 for i in range(n))
                        if Q.val(Floc,Q.mark(u)):
                            assert all(par(mask&w)==b for mask,b in eq)
                            U=dict(zip(v,u))
                            assert all(any(U[i]==b for i,b in cs[g]) for g in inside)
                            assert tuple(int(any(U[i]==b for i,b in cs[g] if i in V)) for g in crossing)==z
                            reps[(y,z)]=u;stats['leaf_successes']+=1
                            break
        else:
            if len(node.children)!=2:return None
            a,b=node.children
            if not a.variables or not b.variables or set(a.variables)&set(b.variables) or a.variables+b.variables!=v:return None
            p,q=walk(a),walk(b)
            if p is None or q is None:return None
            pc,P=p;qc,Qr=q
            A=set(a.variables);Bset=set(b.variables)
            newly=[i for i in inside if support[i]&A and support[i]&Bset]
            yset=set(ys)
            for (yl,zl),l in P.items():
                for (yr,zr),r0 in Qr.items():
                    stats['pairs']+=1
                    y=yl^yr
                    if y not in yset:continue
                    dl=dict(zip(pc,zl));dr=dict(zip(qc,zr))
                    if not all(dl[g] or dr[g] for g in newly):continue
                    z=tuple(int(dl.get(g,0) or dr.get(g,0)) for g in crossing)
                    reps.setdefault((y,z),l+r0)
        assert len(reps)<=2**(j+k)
        return crossing,reps
    out=walk(tree)
    if out is None:return None,stats
    cross,reps=out
    assert not cross
    path=reps.get((target,()))
    if path is None:return None,stats
    w=[0]*m
    for i,z in zip(tree.variables,path):w[i]=z
    assert dotcols(cols,w)==target and Q.val(F,Q.mark(w))
    return bytes(Q.mark(w)),stats
