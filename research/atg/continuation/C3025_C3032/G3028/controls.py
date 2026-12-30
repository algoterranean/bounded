"""Actual mixed-support ER proof and exact full-prefix boundary pruning."""
from pathlib import Path
import itertools,collections,sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2865_C2872/R2865'),str(base/'C2537_C2544/R2537')]
import menu as M
import native_prefix as P
# Original F: x=t=y=z, full private assignments exactly 0000,1111.
# Intermediate t is unassigned during the first prefix/bridge branches,
# ensuring real derived (not just immediate empty-input) side proofs.
F=[M.cl(c) for c in [[(0,False),(3,True)],[(0,True),(3,False)],
                      [(3,False),(1,True)],[(3,True),(1,False)],
                      [(3,False),(2,True)],[(3,True),(2,False)]]]
n=4;q=3;H=[];owners=[];slots={};pairs=list(itertools.combinations(range(q),2))
for i in range(q):
    H.extend(M.cl((i*n+v,b) for v,b in c) for c in F)
    owners.extend([i]*len(F))
nvar=q*n
for i,j in pairs:
    sels=[]
    for v in range(n):
        for b in (False,True):
            s=nvar;nvar+=1;slots[i,j,v,b]=s;sels.append((s,True))
            H.extend([M.cl([(s,False),(i*n+v,b)]),M.cl([(s,False),(j*n+v,not b)])]);owners.extend([None,None])
    H.append(M.cl(sels));owners.append(None)
def cint(c):return tuple(v+1 if b else -v-1 for v,b in c)
E=P.ER([cint(c) for c in H],nvar)
# Mixed AND definitions are actually used by proof; pair clauses have
# explicitly supplied two-hint RUP via their mixed extension axioms.
def manual(c,u,v):
    c=tuple(sorted(set(c),key=lambda x:(abs(x),x)))
    E.rec.append(['r',list(c),[u,v]])
    return E.add(c)
anchors=[E.And(i*n+1,i*n+4) for i in range(q)]
for i,a in enumerate(anchors):E.rup((-(i*n+1),a))
for i,j in pairs:
    a,b=anchors[i],anchors[j]
    for l,r in [(a,b),(-a,-b)]:
        z=E.And(l,r);h=E.rup((-z,));ax=E.idx[tuple(sorted((z,-l,-r),key=lambda x:(abs(x),x)))]
        manual((-l,-r),h,ax)
E.rup((anchors[0],));terminal0=E.rup(())
records,terminal=P.expand(E,terminal0);proof=P.encode_proof(records,terminal)
raw=P.raw([sorted(c) for c in H]);assert P.check_er_native(raw,proof) and not P.check_er_native(raw,proof[:-1])
print('actual mixed native raw',len(raw),'proof',len(proof),'records',len(records),flush=True)
# Flatten extension definitions as initial axioms; conservative existential
# extension semantics used in the mathematical argument, not assumed
# equivalent to adding arbitrary clauses. Dynamic clause index mapping.
ext=[];HH=H.copy()
for r in records:
    if r[0]=='e':
        _,z,a,b=r
        ext.append((z-1,a,b,len(HH)))
        HH.extend(M.cl((abs(l)-1,l>0) for l in c) for c in [(-z,a),(-z,b),(z,-a,-b)])
pi=[('ax',i,c) for i,c in enumerate(HH)];mp=list(range(len(H)));ee=0
def cllit(xs):return M.cl((abs(t)-1,t>0) for t in xs)
for rec in records:
    tag=rec[0]
    if tag=='e':
        j=ext[ee][3];ee+=1;mp.extend([j,j+1,j+2]);continue
    if tag=='w':
        _,p,c=rec;assert pi[mp[p]][-1]<=cllit(c);mp.append(mp[p]);continue
    if tag=='t':
        raise AssertionError('fixture does not need taut proof rows')
    assert tag=='s',rec
    _,a,b,x,c=rec;A,B=mp[a],mp[b];v=abs(x)-1
    if x<0:A,B=B,A
    ca,cb=pi[A][-1],pi[B][-1]
    if (v,True) not in ca:idx=A
    elif (v,False) not in cb:idx=B
    else:
        idx=len(pi);pi.append(('r',A,B,v,M.res(ca,cb,v)))
    assert pi[idx][-1]<=cllit(c);mp.append(idx)
pi=pi[:mp[terminal]+1];M.verify(HH,pi)
# Confirm genuinely mixed extension clause lies in final ancestry.
todo=[len(pi)-1];seen=set();ax=set()
while todo:
    j=todo.pop()
    if j in seen:continue
    seen.add(j);r=pi[j]
    if r[0]=='ax':ax.add(r[1])
    else:todo.extend(r[1:3])
color={v: (frozenset((v//n,)) if v<q*n else frozenset()) for v in range(nvar)}
mixed_ax=[]
for z,a,b,j in ext:
    color[z]=color[abs(a)-1]|color[abs(b)-1]
    if len(color[z])>1:mixed_ax.append(j)
assert any(any(k in ax for k in range(j,j+3)) for j in mixed_ax)
print('pure resolution with extension axioms DAG',len(pi),'actual mixed extension rows in ancestry',sum(k in ax for j in mixed_ax for k in range(j,j+3)),flush=True)
def restrict_clause(c,r):
    if any(v in r and r[v]==b for v,b in c):return None
    return M.cl((v,b) for v,b in c if v not in r)
def bit(l,r):return r[abs(l)-1] == (l>0)
def boundary_prune(prefs,order):
    base={s:False for s in slots.values()}
    for i,p in enumerate(prefs):base.update((i*n+v,b) for v,b in zip(order,p))
    for i,j in pairs:
        k=next(k for k in range(len(prefs[i])) if prefs[i][k]!=prefs[j][k])
        base[slots[i,j,order[k],prefs[i][k]]]=True
    support={v:(frozenset() if v in base else frozenset((v//n,))) for v in range(nvar)}
    J=set();own=owners.copy()
    for z,a,b,k in ext:
        s,t=support[abs(a)-1],support[abs(b)-1];u=s|t;support[z]=u
        if len(u)>1:
            if len(s)==1:J.add(abs(a)-1)
            if len(t)==1:J.add(abs(b)-1)
        own.extend([next(iter(u)) if len(u)==1 else None]*3)
    J=sorted(J);Ji=[[j for j in J if support[j]==frozenset((i,))] for i in range(q)]
    forbidden=[set() for _ in range(q)];count=collections.Counter()
    for bs in itertools.product((False,True),repeat=len(J)):
        r=base|dict(zip(J,bs));key=[tuple(r[v] for v in js) for js in Ji]
        for z,a,b,k in ext:
            if len(support[z])!=1:
                r[z]=bit(a,r) and bit(b,r)
        # Every mixed definition and original selector row satisfied.
        done=[]
        for j,c in enumerate(HH):
            c1=restrict_clause(c,r)
            if c1 is None:continue
            assert own[j] is not None,('mixed surviving row',j,c1)
            if not c1:done.append(own[j])
            else:assert all(support[v]==frozenset((own[j],)) for v,b in c1)
        if done:side=done[0];count['empty']+=1
        else:
            H1,P1=M.restrict(HH,pi,r);C=M.verify(H1,P1);lab=[]
            for k,p in enumerate(P1):
                if p[0]=='ax':
                    c=C[k];assert c
                    s=next(iter(support[next(iter(c))[0]]))
                    assert all(support[v]==frozenset((s,)) for v,b in c)
                else:
                    _,a,b,v,_=p;assert lab[a]==lab[b];s=lab[a]
                lab.append(s)
            side=lab[-1];count['derived']+=1
        forbidden[side].add(key[side]);count['branches']+=1
    allbad=[i for i in range(q) if len(forbidden[i])==2**len(Ji[i])]
    assert allbad
    # Validate chosen copy against genuine full actual Val reference.
    i=allbad[0]
    print('prefix',prefs,'pure boundary',len(J),'branch counts',dict(count),'forbidden sizes',list(map(len,forbidden)),'prune',i,flush=True)
    return i,count,len(J)
order=(1,2,0,3);front=[()];truth={(False,)*n,(True,)*n};cnt=collections.Counter();peak=0
for t in range(n):
    front=[p+(b,) for p in front for b in (False,True)]
    while len(front)>2:
        prefs=front[:3];i,c,m=boundary_prune(prefs,order);cnt.update(c);peak=max(peak,m)
        bad=prefs[i];assert not any(tuple(w[j] for j in order)[:len(bad)]==bad for w in truth)
        front.remove(bad)
    assert all(tuple(w[j] for j in order)[:t+1] in front for w in truth)
Fraw=P.raw([sorted(c) for c in F])
out=[]
for p in front:
    w=[False]*n
    for j,b in zip(order,p):w[j]=b
    # independent marked raw parser and ordinary SAT valuation
    if all(any(w[abs(l)-1]==(l>0) for l in c) for c in P.parse_raw(Fraw)):out.append(tuple(w))
assert set(out)==truth and peak>0 and cnt['derived']>0
print('actual all-witness extraction',len(out),'peak mixed boundary',peak,dict(cnt),flush=True)
