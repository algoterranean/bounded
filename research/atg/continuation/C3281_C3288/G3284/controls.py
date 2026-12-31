"""Actual source threshold via forced max-flow certificates and native matching CNFs."""
from collections import deque
from itertools import product,combinations
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3257_C3264/G3260'))
from lift3260 import *
from source3244 import g
def matching(adj,available):
    hit={}
    def aug(i,seen):
        for y in adj[i]:
            if y not in available or y in seen:continue
            seen.add(y)
            if y not in hit or aug(hit[y],seen):
                hit[y]=i;return True
        return False
    for i in range(len(adj)):
        if not aug(i,set()):return None
    return tuple(next(y for y,x in hit.items() if x==i)for i in range(len(adj)))
def network(adj,m,forced):
    d=len(adj);s=d+m;t=s+1;inf=d+m+1
    cap={}
    for i,Nb in enumerate(adj):
        cap[s,i]=inf if i==forced else 1
        for y in Nb:cap[i,d+y]=inf
    for y in range(m):cap[d+y,t]=1
    return cap,s,t
def maxflow(cap,s,t):
    arcs=set(cap)|{(v,u)for u,v in cap};rr={e:cap.get(e,0)for e in arcs}
    # Edmonds-Karp shortest augmenting paths
    while True:
        prev={s:None};Q=deque([s])
        while Q and t not in prev:
            u=Q.popleft()
            for a,b in sorted(arcs):
                if a==u and rr[a,b]>0 and b not in prev:prev[b]=u;Q.append(b)
        if t not in prev:
            cut=set(prev);break
        path=[];u=t
        while u!=s:path.append((prev[u],u));u=prev[u]
        w=min(rr[e]for e in path)
        for u,v in path:rr[u,v]-=w;rr[v,u]+=w
    f={e:c-rr[e]for e,c in cap.items()}
    value=sum(z for (a,b),z in f.items()if a==s)
    # Explicit independently checkable integral flow and cut certificate.
    assert all(0<=f[e]<=cap[e]for e in cap)
    for v in {a for e in cap for a in e}-{s,t}:
        assert sum(z for (a,b),z in f.items()if b==v)==sum(z for (a,b),z in f.items()if a==v)
    assert value==sum(z for (a,b),z in f.items()if b==t)
    assert s in cut and t not in cut
    assert value==sum(c for (a,b),c in cap.items()if a in cut and b not in cut)
    return value,cut,f
def threshold(adj,m):
    d=len(adj);vals=[];certs=[]
    for u in range(d):
        C,s,t=network(adj,m,u);v,S,f=maxflow(C,s,t)
        assert u in S
        vals.append(v-d+1);certs.append((C,S,f))
    return min(vals),certs
class MatchCNF:
    def __init__(self,adj,bs):
        self.adj=adj;self.bs=bs;self.m=len(bs);self.w=len(bs[0]);self.n=self.m*self.w
        self.cores=[]
        for j,b in enumerate(bs):
            s=j*self.w;C=xor_gate(s,s+1,s+self.w-1)+[((s+i,v),)for i,v in enumerate(b)]
            self.cores.append(signed(C))
        self.edges={}
        for i,nb in enumerate(adj):
            for y in nb:self.n+=1;self.edges[i,y]=self.n
        rows=[]
        for i,nb in enumerate(adj):
            es=[self.edges[i,y]for y in nb];rows.append(tuple(es))
            rows += [(-u,-v) for u,v in combinations(es,2)]
        for y in range(self.m):
            es=[z for (i,b),z in self.edges.items()if b==y]
            rows += [(-u,-v)for u,v in combinations(es,2)]
        for (i,y),z in self.edges.items():rows += [(-z,)+tuple(c)for c in self.cores[y]]
        self.rows=rows;self.raw=raw(from_signed(rows))
    def assign(self,match):
        a=[0]*self.n
        for j,b in enumerate(self.bs):a[j*self.w:(j+1)*self.w]=b
        for (i,y),z in self.edges.items():a[z-1]=int(match[i]==y)
        return tuple(a)
    def cert(self,match):
        assert len(set(match))==len(match) and all(y in self.adj[i]for i,y in enumerate(match))
        src=[r for y in match for r in self.cores[y]]+[(z if match[i]==y else -z,)for (i,y),z in self.edges.items()]
        bb=list(src);flags=[]
        for clause in self.rows:
            k=self.n+len(flags)+1;flags.append(k)
            bb += [(-k,-l)for l in clause]+[(k,)+tuple(clause)]
        last=len(bb);bb.append(tuple(flags));p=Proof(bb,last)
        units=[p.rup((-f,))for f in flags];cur=last
        for f,u in zip(flags,units):
            if f in p.db[cur]:cur=p.res(cur,u,f)
        assert not p.db[cur]
        rr=tuple(N.encode_formula(from_signed(bb)))+(1,);pr=encode_proof(p.rec,cur)
        assert check_er_native(rr,pr) and not check_er_native(rr,pr[:-1])
        return len(p.rec),len(rr),len(pr)

adj=((0,1),(1,2,3),(2,3,4));m=5;ell,certs=threshold(adj,m)
assert ell==2
assert matching(adj,set(range(m))) is not None
checks=0;small=None
for bits in product((0,1),repeat=m):
    missing={i for i,b in enumerate(bits)if b};a=set(range(m))-missing
    match=matching(adj,a)
    if len(missing)<ell:assert match is not None
    if match is None and (small is None or len(missing)<small):small=len(missing)
    brute=any(len(set(t))==len(t) and set(t)<=a for t in product(*adj))
    assert bool(match is not None)==brute
    checks+=1
assert small==ell
print('forced-flow certificates',len(certs),'exact subsets',checks,'optimal threshold',ell,flush=True)
# Toy generator: actual source seeds, output duplicates forbidden for Hall capacity.
imgs=tuple(g(s)for s in product((0,1),repeat=3))
outs=tuple(b for b in product((0,1),repeat=4)if b not in imgs)
E,ep=carrier((0,1),outs[0]);prefix=[];qcount=0;valcount=0;prr=prb=mrb=0
# Genuine canonical preceding source Q; choose rotation from actual full record.
T=MatchCNF(adj,imgs[:m]);a=T.assign(matching(adj,set(range(m))))
z,ok=real_reply(E,ep,3,T.raw,a);assert ok
prefix.append(z);qcount+=1
j=(len(z)+sum(O.unmark(O.fields(z)[4])))%8
for missing in ({0},{0,1},{3,4}):
    bs=[];p=n=0
    for y in range(m):
        if y in missing:bs.append(outs[(j+n)%8]);n+=1
        else:bs.append(imgs[(j+p)%8]);p+=1
    assert len(set(bs))==m
    T=MatchCNF(adj,bs);match=matching(adj,set(range(m))-missing)
    good=0
    for t in product(*adj):
        a=T.assign(t);want=len(set(t))==len(t) and not(set(t)&missing)
        assert bool(N.raw_verify(T.raw,a))==want;valcount+=1
        if len(set(t))==len(t):
            _,ok=real_reply(E,ep,3,T.raw,a);assert ok==want;qcount+=1
        good+=want
    assert bool(good)==(match is not None)
    if match is not None:
        k,r,p=T.cert(match);prr+=k;mrb+=r;prb+=p
    else:
        # Actual certified Hall obstruction S={0}, N(S)={0,1}.
        # Local t=1 selection of either core is a literal threshold CNF.
        # Both outside toy range, derive negative selectors then empty clause.
        loc=MatchCNF(((0,1),),bs[:2])
        P0=Proof(loc.rows,-1)
        for v in loc.edges.values():P0.rup((-v,))
        cur=P0.rup(())
        pr=encode_proof(P0.rec,cur)
        rr=tuple(N.encode_formula(from_signed(loc.rows)))+(1,)
        assert check_er_native(rr,pr) and not check_er_native(rr,pr[:-1])
        # matching deficiency exactly 1: remaining demands have distinct 2,3.
        assert 2 in adj[1] and 3 in adj[2]
        assert matching(adj,set(range(m))-missing) is None
        local_ell=2;local_missing=len(missing & {0,1})
        assert local_missing-local_ell==0
        print('actual local Hall proof',len(P0.rec),'records',len(rr),'raw bits',len(pr),'proof bits','deficiency',1,'local slack',0,flush=True)
    print('actual menu missing',sorted(missing),'matching',match,'literal accepted matchings',good,'raw bits',len(T.raw),flush=True)
print('actual native Val',valcount,'Q',qcount,'ER records',prr,'miter bits',mrb,'proof bits',prb,flush=True)
