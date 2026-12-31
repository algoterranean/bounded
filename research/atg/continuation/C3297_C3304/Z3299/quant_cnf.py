"""Actual prenex-CNF component residuals and bounded ordered-width game solver."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3217_C3224/D3218'))
from rank_sat import N
def vals(n):return product((0,1),repeat=n)
def mk(sc,p,q,allowed):
    # Shared p,q in each innermost connected component, arbitrary
    # local forbidden boundary tuples encoded as guarded clauses.
    clauses=[[(p,True)],[(p,False),(q,True)],[(q,False),(p,True)]]
    for t in vals(len(sc)):
        if not allowed(t):
            clauses.append([(j,not z)for j,z in zip(sc,t)]+[(p,False)])
    clauses.extend([[(j,False),(j,True)]for j in sc+(p,q)])
    return clauses
# Prefix E a, A b, E c, A d, E all component internals; free y.
scopes=[(0,1,4),(1,2),(2,3)]
ins=[(5,6),(7,8),(9,10)]
C=[mk(sc,*pq,f)for sc,pq,f in zip(scopes,ins,[
    lambda t:(t[0] or t[1]) if not t[2] else t[0]==t[1],
    lambda t:t[0]==t[1],lambda t:True])]
full=N.encode_formula(sum(C,[]))
raws={};actual={};S={};comps={}
for i,(sc,pq,clauses) in enumerate(zip(scopes,ins,C)):
    names=sc+pq;ids={v:j for j,v in enumerate(names)}
    for u in vals(len(sc)):
        remap=[[(ids[j],b)for j,b in cl]for cl in clauses]
        remap += [[(ids[j],bool(z))]for j,z in zip(sc,u)]
        idx=len(raws)
        remap += [[(0,True),(0,False)] if (idx>>k)&1 else [(0,False),(0,True)]for k in range(6)]
        raw=N.encode_formula(remap);k=(i,u);raws[k]=raw
        w=next((u+z for z in vals(len(pq)) if N.raw_verify(raw,u+z)),None)
        actual[k]=w
        # Omit a genuine positive that cannot be needed for y=0 winning a=1.
        S[k]=None if i==0 and u==(0,1,0) else w
        if S[k] is not None:assert N.raw_verify(raw,S[k])
checks=0
for v in vals(5):
    for w in vals(6):
        local=True
        for i,(sc,pq) in enumerate(zip(scopes,ins)):
            u=tuple(v[j]for j in sc)
            raw=raws[i,u]
            val=u+tuple(w[j-5]for j in pq)
            local &= N.raw_verify(raw,val)
        assert N.raw_verify(full,v+w)==local;checks+=1
def factor_bit(f,a):sc,t=f;return t[tuple(a[j]for j in sc)]
def elim(mask,y):
    fs=[]
    for i,sc0 in enumerate(scopes):
        sc=tuple(j for j in sc0 if j!=4);tab={}
        for u in vals(len(sc)):
            a=dict(zip(sc,u));a[4]=y
            tab[u]=mask[i,tuple(a[j]for j in sc0)] is not None
        fs.append((sc,tab))
    ptr=[];width=0
    for v in reversed(range(4)):
        hit=[f for f in fs if v in f[0]]
        fs=[f for f in fs if v not in f[0]]
        sep=tuple(sorted(set().union(*(set(sc)for sc,_ in hit))-{v}))
        width=max(width,len(sep));tab={};p={}
        goal=1-v%2
        for r in vals(len(sep)):
            a=dict(zip(sep,r));out=[]
            for z in (0,1):
                a[v]=z;out.append(all(factor_bit(f,a)for f in hit))
            tab[r]=any(out) if goal else all(out)
            p[r]=next((z for z in (0,1)if out[z]==goal),0)
        ptr.append((v,sep,p));fs.append((sep,tab))
    return all(t[()]for _,t in fs),list(reversed(ptr)),width
def leaf(mask,a,y):
    a=dict(a);a[4]=y
    return all(mask[i,tuple(a[j]for j in sc)] is not None for i,sc in enumerate(scopes))
def oracle(mask,a,y):
    v=len(a)
    if v==4:return leaf(mask,a,y)
    out=[oracle(mask,{**a,v:z},y)for z in (0,1)]
    return any(out)if v%2==0 else all(out)
strategies=positive=negative=val_checks=width=0
for y in (0,1):
    for seed in range(33):
        # Include original omitted fixture and many other honest submasks.
        m=S if seed==0 else {k:w if ((j*13+seed*7)^(seed>>1))%11 else None
                            for j,(k,w)in enumerate(actual.items())}
        goal,ptr,wid=elim(m,y);width=max(width,wid)
        assert goal==oracle(m,{},y)
        for opponent in vals(2):
            a={};j=0
            for v,sep,p in ptr:
                if (v%2==0)==goal:a[v]=p[tuple(a[k]for k in sep)]
                else:a[v]=opponent[j];j+=1
            assert leaf(m,a,y)==goal;strategies+=1
            a[4]=y
            if goal:
                positive+=1;z=[]
                for i,sc in enumerate(scopes):
                    key=i,tuple(a[j]for j in sc)
                    ww=m[key];assert ww is not None and N.raw_verify(raws[key],ww)
                    z.extend(ww[len(sc):]);val_checks+=1
                assert N.raw_verify(full,tuple(a[j]for j in range(5))+tuple(z))
            else:
                negative+=1
                i=next(i for i,sc in enumerate(scopes)if m[i,tuple(a[j]for j in sc)] is None)
        if seed==0:assert goal==(y==0)
print('actual component residual raws',len(raws),'source Val equivalence comparisons',checks,'deliberate ambient-positive omissions',sum(actual[k] is not None and S[k] is None for k in S))
print('truth comparisons',66,'winning strategy plays',strategies,'positive',positive,'negative',negative,'actual projected Val checks',val_checks,'max ordered width',width)
