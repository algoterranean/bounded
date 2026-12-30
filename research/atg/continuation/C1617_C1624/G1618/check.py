from itertools import product,combinations
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1618)
def W(n):return list(product((0,1),repeat=n))
def evalcnf(F,w):return all(any(w[j]==p for j,p in cl) for cl in F)
def st(scopes):
    n=len(scopes);parent=list(range(n));out=[];wt=0
    def find(i):
        while parent[i]!=i:i=parent[i]
        return i
    for w,i,j in sorted([(len(scopes[i]&scopes[j]),i,j) for i in range(n) for j in range(i)],reverse=True):
        a,b=find(i),find(j)
        if a!=b:parent[a]=b;out.append((i,j));wt+=w
    bound=sum(sum(x in S for S in scopes)-1 for x in set().union(*scopes))
    return out,wt==bound
def running(scopes,edges):
    for x in set().union(*scopes):
        nodes={i for i,S in enumerate(scopes) if x in S};seen={next(iter(nodes))}
        change=True
        while change:
            old=len(seen)
            for i,j in edges:
                if i in nodes and j in nodes:
                    if i in seen:seen.add(j)
                    if j in seen:seen.add(i)
            change=len(seen)!=old
        if seen!=nodes:return False
    return True
def proj(a,ks):return tuple(a[k] for k in ks)
def join_dp(rows,scopes,edges):
    adj=[[] for _ in scopes]
    for i,j in edges:adj[i].append(j);adj[j].append(i)
    def rec(i,p):
        kids=[(j,rec(j,i)) for j in adj[i] if j!=p]
        sep=sorted(scopes[i]&scopes[p]) if p>=0 else []
        out={}
        for a,local in rows[i]:
            chosen=[]
            for j,msg in kids:
                key=proj(a,sorted(scopes[i]&scopes[j]))
                if key not in msg:break
                chosen.append(msg[key])
            else:
                g=dict(a);g.update(local)
                for m in chosen:
                    assert all(k not in g or g[k]==v for k,v in m.items())
                    g.update(m)
                out.setdefault(proj(a,sep),g)
        return out
    return rec(0,-1).get(())
def live_dp(rows,scopes):
    n=len(rows)
    def subtree(ids):
        V=set().union(*(scopes[i] for i in ids))
        O=set().union(*(scopes[i] for i in range(n) if i not in ids))
        E=sorted(V&O);out={}
        if len(ids)==1:
            for a,loc in rows[ids[0]]:
                g=dict(a);g.update(loc);out.setdefault(proj(a,E),g)
            return E,out
        k=len(ids)//2;Eu,Tu=subtree(ids[:k]);Ew,Tw=subtree(ids[k:])
        # equivalent enumeration of child boundary rows, matching all shared coordinates
        for a,g in Tu.items():
            x=dict(zip(Eu,a))
            for b,h in Tw.items():
                y=dict(zip(Ew,b))
                if any(k in y and y[k]!=d for k,d in x.items()):continue
                z={**x,**y};assert all(k not in h or h[k]==v for k,v in g.items())
                out.setdefault(proj(z,E),{**g,**h})
        return E,out
    return subtree(list(range(n)))[1].get(())
# Original raw verifier
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
trees=brute=rawctrl=good=bad=live=cut=aliases=gated=private=0
for _ in range(220):
    factors=rng.randrange(2,6);pub=6
    # mixing chain/tree scopes and arbitrary cycles, public aliases permitted
    maps=[]
    for i in range(factors):
        if _%3==0:maps.append([i,i+1 if i+1<pub else i])
        else:maps.append([rng.randrange(pub),rng.randrange(pub)])
    clauses=[];scopes=[];rows=[];groups=[]
    for i,mp in enumerate(maps):
        # local 2 public + 1 private, force actual private occurrence
        F=[tuple((rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(4))]
        F.append(((2,0),(2,1)))
        localmap=mp+[pub+i];aidx=rng.choice(mp) if rng.randrange(3)==0 else None
        if len(set(mp))<2:aliases+=1
        if aidx is not None:gated+=1
        S=set(mp);scopes.append(S)
        FC=[tuple((localmap[j],b) for j,b in cl) for cl in F]
        if aidx is not None:FC=[((aidx,0),)+cl for cl in FC]
        clauses+=FC;groups.append(FC)
        rr=[]
        for bits in W(len(S)):
            a=dict(zip(sorted(S),bits))
            ws=[z for z in (0,1) if (aidx is not None and not a[aidx]) or evalcnf(F,[a[mp[0]],a[mp[1]],z])]
            if ws:rr.append((a,{pub+i:ws[0]}))
        rows.append(rr)
    clauses.append(((pub+factors-1,0),(pub+factors-1,1)));raw=Nw.encode_formula(clauses)
    # actual private parser groups every clause with private positions, direct public-only rest
    groups2=[[] for i in range(factors)];pubonly=[]
    for cl in clauses[:-1]:
        ps={j for j,b in cl if j>=pub}
        if not ps:pubonly.append(cl);continue
        assert len(ps)==1;groups2[next(iter(ps))-pub].append(cl)
    assert all(all(c in groups[i] for c in groups2[i]) for i in range(factors))
    private+=1
    E,ok=st(scopes);assert ok==running(scopes,E);trees+=1
    # brute all spanning trees (up to five nodes) validates completeness criterion
    poss=False
    for es in combinations([(i,j) for i in range(factors) for j in range(i)],factors-1):
        seen={0}
        for r in range(factors):
            for i,j in es:
                if i in seen:seen.add(j)
                if j in seen:seen.add(i)
        if len(seen)==factors and running(scopes,es):poss=True;break
    assert poss==ok;brute+=1
    expected=any(all(any(all(a[k]==w[k] for k in a) for a,_ in rr) for rr in rows) for w in W(pub))
    rawctrl+=1
    out=live_dp(rows,scopes);assert bool(out is not None)==expected;live+=1
    if out is not None:
        witness=tuple(out.get(i,0) for i in range(pub+factors));assert Nw.raw_verify(raw,witness);good+=1
    else:bad+=1
    if ok:
        out2=join_dp(rows,scopes,E);assert bool(out2 is not None)==expected
        if out2 is not None:assert Nw.raw_verify(raw,tuple(out2.get(i,0) for i in range(pub+factors)))
    # condition one public cut variable, test exact cutset branch if reduced join tree.
    C={rng.randrange(pub)};reduced=[S-C for S in scopes];E2,ok2=st(reduced)
    if ok2:
        results=[]
        for b in (0,1):
            reduced_rows=[]
            for rr in rows:reduced_rows.append([({k:v for k,v in a.items() if k not in C},{**priv,**{k:a[k] for k in C if k in a}}) for a,priv in rr if all(k not in a or a[k]==b for k in C)])
            out3=join_dp(reduced_rows,reduced,E2)
            if out3 is not None:results.append(out3);assert Nw.raw_verify(raw,tuple(out3.get(i,0) for i in range(pub+factors)))
        assert bool(results)==expected;cut+=1
print(f"join-tree checks {trees}; exhaustive tree criterion {brute}; raw conjunction controls {rawctrl}; liveness {live}; actual positive witnesses {good}, negative support {bad}; conditioned cutsets {cut}; aliases {aliases}, gated {gated}; actual private grouping {private}")
