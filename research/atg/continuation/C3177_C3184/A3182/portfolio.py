"""Paid deterministic structural SAT portfolio over actual unary raw CNF.
Componentwise choose minimum of explicitly computed parameters;
ordinary exact Horn/dual-Horn/2-CNF backdoor search and frontier DP.
No optimizing backdoor or treewidth oracle.
"""
from pathlib import Path
import sys
from itertools import product
from collections import defaultdict
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3169_C3176/A3174'))
from frontier import decode,simplify,edge_order,components,width,orders,solve_component

def residual(F,A):
    G=[]
    for C in F:
        if any(v in A and A[v]==int(b) for v,b in C):continue
        D=tuple((v,b) for v,b in C if v not in A)
        if not D:return None
        G.append(D)
    return G

def horn(F):
    """Least Horn assignment by actual forward chaining."""
    V={v for C in F for v,b in C};A=dict.fromkeys(V,0)
    while True:
        changed=False
        for C in F:
            pos=[v for v,b in C if b]
            assert len(pos)<=1
            if all(A[v] for v,b in C if not b):
                if not pos:return None
                if not A[pos[0]]:A[pos[0]]=1;changed=True
        if not changed:return A

def dual(F):
    A=horn([tuple((v,not b)for v,b in C)for C in F])
    return None if A is None else {v:1-b for v,b in A.items()}

def two_decide(F):
    G=defaultdict(list);V=set()
    for C in F:
        if not C:return False
        assert len(C)<=2
        a,b=C[0],C[-1]
        v,p=a;u,q=b;V|={u,v}
        G[v,not p].append((u,q));G[u,not q].append((v,p))
    def path(a,b):
        seen={a};stack=[a]
        while stack:
            x=stack.pop()
            if x==b:return True
            for y in G[x]:
                if y not in seen:seen.add(y);stack.append(y)
        return False
    return all(not(path((v,False),(v,True))and path((v,True),(v,False)))for v in V)

def two(F):
    """2-SAT decision and prefix self-reduction, explicit witness."""
    if not two_decide(F):return None
    G=list(F);A={}
    for v in sorted({v for C in F for v,b in C}):
        Z=G+[((v,False),)]
        b=0 if two_decide(Z) else 1
        G.append(((v,bool(b)),));A[v]=b
    assert all(any(A[v]==b for v,b in C)for C in F)
    return A

def backdoor(F,kind):
    """Union of excess selected literal variables, two fixed orders.
Any assignment to chosen variables leaves appropriate syntactic class."""
    def build(reverse):
        B=set()
        for C in F:
            V=sorted({v for v,b in C if kind=='two' or b==(kind=='horn')},reverse=reverse)
            B.update(V[2 if kind=='two' else 1:])
        return tuple(sorted(B))
    return min((build(False),build(True)),key=lambda B:(len(B),B))

def branch(F,kind,B):
    body={'horn':horn,'dual':dual,'two':two}[kind]
    tests=0
    for x in product((0,1),repeat=len(B)):
        tests+=1;A=dict(zip(B,x));G=residual(F,A)
        if G is None:continue
        W=body(G)
        if W is not None:
            A.update(W)
            # variables dropped by satisfied clauses are arbitrary
            for C in F:
                for v,b in C:A.setdefault(v,0)
            assert all(any(A[v]==b for v,b in C)for C in F)
            return A,tests
    return None,tests

def component_data(E):
    C=defaultdict(list)
    for c,v,b in E:C[c].append((v,b))
    F=[tuple(C[i])for i in sorted(C)]
    order=min(orders(E),key=width)
    B={kind:backdoor(F,kind)for kind in ('horn','dual','two')}
    costs={'frontier':width(order),**{kind:len(xs)for kind,xs in B.items()}}
    return F,order,B,costs

def prepare(raw):
    F=decode(raw)
    if F is None:return None,None,None
    n=max((v for C in F for v,b in C),default=-1)+1
    G,A=simplify(F,True)
    if G is None:return n,None,None
    return n,A,[component_data(E)for E in components(edge_order(G))]

def solve(raw,only=None):
    n,A,D=prepare(raw)
    if D is None:return None,{'width':0,'global':0,'choices':[],'work':0}
    costs=[r[3]for r in D]
    kinds=('frontier','horn','dual','two')
    p={k:max((z[k]for z in costs),default=0)for k in kinds}
    hybrid=max((min(z.values())for z in costs),default=0)
    choice=[];work=0
    stats={'width':hybrid,'global':min(p.values()),'whole':p,'component':costs,'choices':choice,'work':0}
    for F,E,B,cost in D:
        kind=only or min(kinds,key=lambda k:cost[k]);choice.append(kind)
        if kind=='frontier':
            W,_,w,_=solve_component(E)
        else:
            W,w=branch(F,kind,B[kind])
        work+=w;stats['work']=work
        if W is None:return None,stats
        assert not set(A)&set(W);A.update(W)
    return tuple(A.get(v,0)for v in range(n)),stats
