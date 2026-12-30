"""Actual local bounded-degree prefix contraction and Horn completion,
never constructs a global (K+1)-copy proof."""
from pathlib import Path
from itertools import product,combinations
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2945_C2952'/'R2945'))
import degree_search as D
P,N,Q=D.P,D.N,D.Q
def backdoor(F):
    E={e for c in F for e in combinations(sorted(set(i for i,b in c if b)),2)}
    B=set()
    for i,j in sorted(E):
        if i not in B and j not in B:B.update((i,j))
    assert all(i in B or j in B for i,j in E);return sorted(B)
def restrict(F,r):
    return [[(i,b) for i,b in c if i not in r] for c in F if not any(i in r and r[i]==b for i,b in c)]
def horn(F,r,wid):
    pos={i for i,b in r.items() if b};changed=True
    while changed:
        changed=False
        for c in restrict(F,r):
            H={i for i,b in c if b};assert len(H)<=1
            if {i for i,b in c if not b}<=pos:
                if not H:return None
                v=next(iter(H))
                if v not in pos:pos.add(v);changed=True
    return [i in pos for i in range(wid)]
def local_search(ax,V,degree):
    # Zero/constant can be admitted initially; extract exact proof prefix.
    if P.one in ax:
        proof=[('a',ax.index(P.one),P.one)];P.verify(ax,proof)
        return True,proof,1
    # R2945's fixture search checks last row is 1. Here if an earlier
    # pending row is already 1, cut after its actual index.
    from collections import deque
    deg=D.deg
    R=[('a',i,p) for i,p in enumerate(ax) if deg(p)<=degree]
    pending=deque(range(len(R)));basis={}
    while pending:
        i=pending.popleft();p=R[i][-1]
        while p and max(p,key=lambda m:(len(m),m)) in basis:
            j=basis[max(p,key=lambda m:(len(m),m))]
            p=p^R[j][-1];R.append(('x',i,j,p));i=len(R)-1
        if not p:continue
        lm=max(p,key=lambda m:(len(m),m));basis[lm]=i
        if p==P.one:
            proof=R[:i+1];P.verify(ax,proof);assert all(deg(x[-1])<=degree for x in proof)
            return True,proof,len(basis)
        if deg(p)<degree:
            for v in V:
                q=P.mul(p,v);assert deg(q)<=degree
                R.append(('m',i,v,q));pending.append(len(R)-1)
    P.verify(ax,R,False)
    return False,R,len(basis)
def pc_impossible(A,ass,degree):
    R=restrict(A,ass);vs=sorted({i for c in R for i,b in c})
    # Direct restricted raw PC falsifiers; actual ordinary formal exponents.
    ax=list(map(P.clausepoly,R))+[P.var(v)^P.mul(P.var(v),v) for v in vs]
    yes,proof,_=local_search(ax,vs,degree)
    return yes,len(proof)
def menu(A,B,seed,K,deg):
    rest=[i for i in B if i not in seed];front=[()];rows=checks=prunes=0
    for v in rest:
        front=[p+(b,) for p in front for b in (False,True)]
        while len(front)>K:
            found=False
            for p in front[:K+1]:
                ass=seed|dict(zip(rest,p))
                bad,cnt=pc_impossible(A,ass,deg);rows+=cnt;checks+=1
                if bad:
                    front.remove(p);prunes+=1;found=True;break
            if not found:raise AssertionError('degree cap unavailable')
    return [seed|dict(zip(rest,p)) for p in front],rows,checks,prunes
total=[0]*7
for r,h in ((2,0),(4,0),(4,2),(6,4),(8,6)):
    # actual one-hot backdoor, two independent free Horn variables
    # conditioned by chosen x. Many original satisfying assignments;
    # fixed h seed leaves at most K projected choices, not unique.
    F=[[(i,True) for i in range(r)]]+[[(i,False),(j,False)] for i,j in combinations(range(r),2)]
    F += [[(i,False),(r+(i%2),True)] for i in range(r)]
    F += [[(r,True),(r,False)],[(r+1,True),(r+1,False)]]
    wid=r+2;raw=N.encode_formula(F);B=backdoor(F);assert B==list(range(r))
    K=r-h;rows=checks=prunes=lifts=qchecks=seeds=0
    for s in product((False,True),repeat=h):
        seed=dict(zip(B[:h],s));out,nr,nc,np=menu(F,B,seed,K,2)
        rows+=nr;checks+=nc;prunes+=np;seeds+=1
        true=[tuple(i==j for i in B) for j in B if all((i==j)==b for i,b in seed.items())]
        assert all(dict(zip(B,w)) in out for w in true)
        got=[]
        for ass in out:
            w=horn(F,ass,wid)
            if w is not None:
                assert N.raw_verify(raw,w);got.append(w);lifts+=1
        assert bool(got)==bool(true)
        if got and qchecks==0:
            code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
            q,tab=N.parse(code,5);M=N.Machine(raw,5,q,lambda st,a,w:tab[N.scan_index(st,a,w)])
            hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
            rec=Q.build(code,raw,hist,1,got[0])
            assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(q,tab));qchecks+=1
    print('r,h,K',r,h,K,'seeds',seeds,'closure records',rows,'tests',checks,'prunes',prunes,'actual Horn lifts',lifts,'raw bits',len(raw),'Q',qchecks)
    total=[a+b for a,b in zip(total,[seeds,rows,checks,prunes,lifts,len(raw),qchecks])]
print('new totals seed fibers / local degree rows / tests / prunes / lifts / raw bits / Q',total)
