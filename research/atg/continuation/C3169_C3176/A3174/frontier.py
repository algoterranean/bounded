"""Exact total SAT decision via deterministic incidence event ordering.
Actual raw parser matches historical unary names. No treewidth oracle.
"""
from collections import defaultdict
from itertools import product

def decode(raw):
    if len(raw)%3 or any(x not in (0,1) for x in raw):return None
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    i=0;F=[]
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;C=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            p=ts[i]==2;i+=1;j=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==j or i>=len(ts) or ts[i]!=5:return None
            C.append((i-j-1,p));i+=1
        if i==len(ts):return None
        i+=1;F.append(tuple(C))
    return tuple(F)

def simplify(F,propagate=True):
    # Deduplicate literal occurrences and remove tautological clauses;
    # preserve variable IDs for exact original-width witness.
    A={};active=[]
    for C in F:
        D=tuple(dict.fromkeys(C));Dset=set(D)
        if any((v,not b) in Dset for v,b in D):continue
        if not D:return None,A
        active.append(D)
    if not propagate:return active,A
    while True:
        rows=[]
        for C in active:
            if any(v in A and A[v]==b for v,b in C):continue
            D=tuple((v,b) for v,b in C if v not in A)
            if not D:return None,A
            rows.append(D)
        active=rows
        units=[D[0] for D in active if len(D)==1]
        if not units:return active,A
        for v,b in units:
            if v in A and A[v]!=b:return None,A
            A[v]=b

def edge_order(F):
    return [(c,v,b) for c,C in enumerate(F) for v,b in C]

def components(E):
    # Connected bipartite variable/clause components, then original-order
    # lists of edges. Deterministic BFS, no width optimizer.
    adj=defaultdict(list)
    for i,(c,v,b) in enumerate(E):
        adj[0,v].append(i);adj[1,c].append(i)
    todo=set(range(len(E)));out=[]
    for i in range(len(E)):
        if i not in todo:continue
        todo.remove(i);queue=[i];edges=[i];vertices=set()
        while queue:
            q=queue.pop();c,v,_=E[q]
            for u in ((0,v),(1,c)):
                if u in vertices:continue
                vertices.add(u)
                for j in adj[u]:
                    if j in todo:todo.remove(j);queue.append(j);edges.append(j)
        out.append([E[j] for j in sorted(edges)])
    return out

def spans(E):
    first={};last={}
    for i,(c,v,b) in enumerate(E):
        for k in ((0,v),(1,c)):
            first.setdefault(k,i);last[k]=i
    return first,last

def width(E):
    """Cut after each edge: number vertices incident on both sides."""
    first,last=spans(E);add=defaultdict(int);remove=defaultdict(int)
    for v,i in first.items():
        if i<last[v]:add[i]+=1;remove[last[v]]+=1
    w=cur=0
    for i in range(len(E)):
        cur+=add[i]-remove[i];w=max(w,cur)
    assert cur==0
    return w

def orders(E):
    return [E,sorted(E,key=lambda t:t[1]),list(reversed(E)),
            sorted(E,key=lambda t:-t[1])]

def choose_orders(F):
    return [min(orders(E),key=width) for E in components(edge_order(F))]

def solve_component(E):
    first,last=spans(E);w=width(E)
    # Key: exact live vertex assignments / satisfaction flags. Store a
    # full representative variable assignment for actual witness lift.
    table={():({}, {})};live=set();work=0;maxstates=1
    for i,(c,v,b) in enumerate(E):
        out={};vl=(0,v);cl=(1,c)
        if first[vl]==i:live.add(vl)
        if first[cl]==i:live.add(cl)
        nxt=live-{u for u in (vl,cl) if last[u]==i}
        order=sorted(nxt)
        for a,flags in table.values():
            choices=(0,1) if first[vl]==i else (a[v],)
            for z in choices:
                work+=1;aa=a.copy();ff=flags.copy();aa[v]=z
                ff[c]=ff.get(c,False) or z==b
                if last[cl]==i:
                    if not ff[c]:continue
                    del ff[c]
                key=tuple(aa[j] if s==0 else int(ff[j]) for s,j in order)
                out.setdefault(key,(aa,ff))
        table=out;live=nxt;maxstates=max(maxstates,len(table))
        assert len(table)<=2**w
        if not table:return None,w,work,maxstates
    assert not live and set(table)=={()}
    return table[()][0],w,work,maxstates

def solve(raw,propagate=True,details=False):
    F=decode(raw)
    if F is None:return None,('malformed',0,0,0,0)
    orig=max((v for C in F for v,b in C),default=-1)+1
    G,A=simplify(F,propagate)
    if G is None:return None,('unit-conflict',0,0,0,0)
    compiled=choose_orders(G)
    w=max(map(width,compiled),default=0);cost=peak=0
    raww=width(edge_order(G));varw=width(sorted(edge_order(G),key=lambda e:e[1]))
    for E in compiled:
        ans,w1,c,p=solve_component(E);cost+=c;peak=max(peak,p)
        assert w1<=w
        if ans is None:return None,('frontier',w,raww,varw,cost,peak)
        assert not (set(A)&set(ans));A.update(ans)
    return tuple(A.get(v,0) for v in range(orig)),('frontier',w,raww,varw,cost,peak)
