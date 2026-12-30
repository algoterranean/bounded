"""Exact deterministic finite monotone DAG refuter via disjoint-petal conditional counts.
No probabilistic sampler. Graph outputs are YES cliques or NO g-partite graphs.
"""
from itertools import combinations, product
from math import factorial

def canon(a):
    a=frozenset(a)
    return a if len(a)>=2 else frozenset()

def term_clique(a, K): return a <= K
def rainbow(a, c): return len({c[i] for i in a}) == len(a)

def max_family(l,r):
    b=1
    for j in range(1,l+1): b=1+j*(r-1)*b
    return b

def find_sunflower(f,l,r):
    """Input distinct sets |a|<=l, |f|>B_l; recursion depth <=l."""
    assert len(set(f))==len(f)>max_family(l,r)
    assert all(len(x)<=l for x in f)
    chosen=[]; touched=set()
    for a in f:
        if not (a&touched):
            chosen.append(a); touched |= a
            if len(chosen)==r: return frozenset(),chosen
    assert l>0
    for x in sorted(touched):
        picked=[a for a in f if x in a]
        if len(picked)>max_family(l-1,r):
            core,rows=find_sunflower([a-{x} for a in picked],l-1,r)
            return core|{x},[a|{x} for a in rows]
    raise AssertionError("constructive sunflower counting contradiction")

def order_f(f):return sorted(f,key=lambda a:(len(a),tuple(sorted(a))))

def compress(f,l,r,neg_events):
    f={canon(a) for a in f}
    while len(f)>max_family(l,r):
        core,rows=find_sunflower(order_f(f),l,r)
        assert all(a&b==core for a,b in combinations(rows,2))
        neg_events.append((core,tuple(a-core for a in rows)))
        f=set(f)-set(rows)|{canon(core)}
    return f

def approx(circuit,l,r):
    fams=[]; pos_events=[]; neg_events=[]
    for gate in circuit:
        op,*args=gate
        if op=="const": f={frozenset()} if args[0] else set()
        elif op=="edge": f={frozenset(args)}
        elif op=="or":
            a,b=args; f=fams[a]|fams[b]
            f=compress(f,l,r,neg_events)
        elif op=="and":
            a,b=args; f=set()
            for x,y in product(fams[a],fams[b]):
                z=x|y
                if len(z)>l: pos_events.append(z)
                else:f.add(z)
            f=compress(f,l,r,neg_events)
        else:raise ValueError(op)
        fams.append(f)
    return fams,pos_events,neg_events

def run_circuit(circuit,edge):
    v=[]
    for op,*a in circuit:
        if op=="const": v.append(bool(a[0]))
        elif op=="edge":v.append(edge(*a))
        elif op=="or": v.append(v[a[0]] or v[a[1]])
        elif op=="and":v.append(v[a[0]] and v[a[1]])
        else:raise ValueError(op)
    return v[-1]

def extend(verts,partial,g):
    verts=sorted(verts)
    unknown=[v for v in verts if partial[v]<0]
    for xs in product(range(g),repeat=len(unknown)):
        yield dict(zip(unknown,xs))

def color_at(i,partial,assn):
    return partial[i] if partial[i]>=0 else assn[i]

def nonrainbow_local(a,partial,g,core_values=()):
    vals=[partial[i] for i in a if partial[i]>=0]+list(core_values)
    u=sum(partial[i]<0 for i in a)
    count=g**u
    if len(vals)!=len(set(vals)):return count
    distinct=1
    for j in range(u):distinct*=max(0,g-len(vals)-j)
    return count-distinct

def event_weight(event,partial,g,scale=None):
    """Number of all completions where sunflower compression can falsely add.
    For terminal event use tag (A,None), ordinary nonrainbow.
    """
    core,petals=event
    free=sum(x<0 for x in partial)
    if petals is None:
        inside=sum(partial[i]<0 for i in core)
        return nonrainbow_local(core,partial,g)*g**((free if scale is None else scale)-inside)
    union=set(core)
    for p in petals:
        assert not union.intersection(p)
        union.update(p)
    outside=(free if scale is None else scale)-sum(partial[i]<0 for i in union)
    total=0
    for assignment in extend(core,partial,g):
        vals=[color_at(i,partial,assignment) for i in core]
        if len(vals)!=len(set(vals)):continue
        ways=1
        for p in petals:
            ways*=nonrainbow_local(p,partial,g,vals)
        total+=ways
    return total*g**outside

def bad_event(event,c):
    core,petals=event
    if petals is None:return not rainbow(core,c)
    return rainbow(core,c) and all(not rainbow(core|p,c) for p in petals)

def choose_coloring(events,n,g):
    p=[-1]*n
    # Common fixed denominator uses max support, not global uncolored count.
    scale=max((len(c)+sum(map(len,ps)) if ps is not None else len(c) for c,ps in events),default=0)
    initial=sum(event_weight(e,p,g,scale) for e in events)
    denom=g**scale
    if initial>=denom:return None,initial,denom
    prev=initial; divisions=0
    for i in range(n):
        ws=[]
        for x in range(g):
            p[i]=x
            ws.append(sum(event_weight(e,p,g,scale) for e in events))
        assert sum(ws)==g*prev
        x=min(range(g),key=ws.__getitem__);p[i]=x
        assert ws[x]<=prev
        prev=ws[x]; divisions+=1
    assert not any(bad_event(e,p) for e in events)
    return p,initial,denom

def refute(circuit,n,k,l,r):
    assert k>l and g_legal(circuit,n)
    g=k-1
    fams,pos,neg=approx(circuit,l,r)
    if not fams[-1]:
        for K0 in combinations(range(n),k):
            K=frozenset(K0)
            if all(not x<=K for x in pos):
                assert not run_circuit(circuit,lambda i,j:i!=j and i in K and j in K)
                return ("YES",K,len(pos),len(neg))
        return None
    choose=order_f(fams[-1])[0]
    col,num,den=choose_coloring(neg+[(choose,None)],n,g)
    if col is None:return None
    assert run_circuit(circuit,lambda i,j:i!=j and col[i]!=col[j])
    return ("NO",col,len(pos),len(neg),num,den)

def g_legal(circuit,n):
    if not circuit:return False
    for i,(op,*a) in enumerate(circuit):
        if op=="const":
            if len(a)!=1 or a[0] not in (0,1):return False
        elif op=="edge":
            if len(a)!=2 or not(0<=a[0]<a[1]<n):return False
        elif op in ("and","or"):
            if len(a)!=2 or any(not 0<=j<i for j in a):return False
        else:return False
    return True

def params(ell):
    l=ell+1; g=2*l*l; k=g+1; a=ell+2
    # Choose all t>=T with 3((l+1)! (a t)^l)^2 <= 2^(t-1).
    # Monotonic persistence follows (1+1/t)^(2l) <=2 for t>=4l.
    T=max(4*l,2)
    while 3*(factorial(l+1)*(a*T)**l)**2>2**(T-1):T+=1
    N=max(2**(T-1)+1,2*k,4*2**k*factorial(k),4)
    return k,l,g,a,T,N

def check_certificate(circuit,n,k,certificate):
    """Literal counterexample check; no use of approximation or score logs."""
    if not g_legal(circuit,n) or certificate is None:return False
    tag,data,*_ = certificate
    if tag=="YES":
        K=set(data)
        if len(K)!=k or any(not 0<=u<n for u in K):return False
        bit=lambda i,j:i in K and j in K and i!=j
        target=True
    elif tag=="NO":
        if len(data)!=n or any(not 0<=c<k-1 for c in data):return False
        bit=lambda i,j:i!=j and data[i]!=data[j]
        target=False
    else:return False
    # Independently build actual full adjacency matrix then test original DAG.
    G=[[bit(i,j) for j in range(n)] for i in range(n)]
    if any(G[i][i] or G[i][j]!=G[j][i] for i in range(n) for j in range(n)):return False
    values={}
    for i,(op,*a) in enumerate(circuit):
        if op=="edge":value=G[a[0]][a[1]]
        elif op=="const":value=bool(a[0])
        elif op=="and":value=all(values[j] for j in a)
        else:value=any(values[j] for j in a)
        values[i]=value
    return values[len(circuit)-1]!=target
