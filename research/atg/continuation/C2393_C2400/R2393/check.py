"""Exact historical marked raw CNF ↔ natural sorted-clique encoding.
No clause counts or vertex rank packing in the forward construction.
"""
from pathlib import Path
from itertools import product,combinations
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'));import outer as Q
N=Q.N

def parse_hist(F):
    raw=Q.unmark(F)
    if raw is None or len(raw)%3:return None
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    groups={};i=0
    while i<len(ts):
        if ts[i]!=0:return None
        row=i;i+=1;L={}
        while i<len(ts) and ts[i]!=1:
            p=i
            if ts[i] not in (2,3):return None
            s=ts[i]==2;i+=1;a=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==a or i>=len(ts) or ts[i]!=5:return None
            L[p]=(i-a-1,s);i+=1
        if i>=len(ts):return None
        groups[row]=L;i+=1
    return ts,groups

# Marker-preserving graph word: unary m, zero, unary k, zero, ordered m² matrix.
def graph(A,k):
    m=len(A);assert all(len(row)==m for row in A) and k>=0
    return Q.mark([1]*m+[0]+[1]*k+[0]+[int(v) for row in A for v in row])
def parse_graph(G):
    raw=Q.unmark(G)
    if raw is None:return None
    try:m=raw.index(0);j=raw.index(0,m+1)
    except ValueError:return None
    k=j-m-1
    if k>m or len(raw)!=j+1+m*m:return None
    A=[raw[j+1+i*m:j+1+(i+1)*m] for i in range(m)]
    if any(A[i][i] for i in range(m)) or any(A[i][j]!=A[j][i] for i in range(m) for j in range(m)):return None
    return A,k

def cmark(m,ids):
    return Q.mark([int(v==i) for i in ids for v in range(m)])
def cdecode(G,w):
    p=parse_graph(G);raw=Q.unmark(w)
    if p is None or raw is None:return None
    A,k=p;m=len(A)
    if len(raw)!=k*m:return None
    ids=[]
    for i in range(k):
        h=raw[i*m:(i+1)*m]
        if h.count(1)!=1:return None
        ids.append(h.index(1))
    if any(i>=j or not A[i][j] for i,j in combinations(ids,2)):return None
    return ids
def cval(G,w):return cdecode(G,w) is not None

def h_to_graph(F):
    p=parse_hist(F)
    if p is None:return graph(((0,0),(0,0)),2)
    ts,groups=p;n=len(ts);K=n+1;M=K*K
    # r,c token-position coordinate; dummy c=n (including final sentinel row n)
    def kind(v):
        r,c=divmod(v,K)
        if r in groups:return groups[r].get(c) # None means inactive
        if c==n:return () # dummy, always active
        return None
    vs=[kind(v) for v in range(M)]
    def edge(v,w):
        a,b=vs[v],vs[w]
        if v//K==w//K or a is None or b is None:return 0
        return int(a==() or b==() or a[0]!=b[0] or a[1]==b[1])
    A=[[edge(v,w) for w in range(M)] for v in range(M)]
    return graph(A,K)
def h_lift(F,w):
    p=parse_hist(F);a=Q.unmark(w)
    if p is None or a is None or not Q.val(F,w):return bytearray()
    ts,groups=p;n=len(ts);K=n+1;ids=[]
    for r in range(K):
        c=n if r not in groups else min(p for p,(i,s) in groups[r].items() if bool(a[i])==s)
        ids.append(r*K+c)
    return cmark(K*K,ids)
def h_project(F,w):
    p=parse_hist(F);G=h_to_graph(F);ids=cdecode(G,w)
    if p is None or ids is None:return bytearray()
    ts,groups=p;n=len(ts);K=n+1
    assert [v//K for v in ids]==list(range(K))
    width=max((i+1 for L in groups.values() for i,s in L.values()),default=0)
    a=[0]*width
    for v in ids:
        r,c=divmod(v,K)
        if r in groups:
            i,s=groups[r][c]
            if s:a[i]=1
    return Q.mark(a)

# Reverse: fixed coordinate primary x(i,v), auxiliary prefix OR p(i,j).
# All blocks fixed; positions of graph edge checks are independent of graph data.
TA=bytes([0,2,4,5,3,4,5,1]);TB=bytes([0,2,4,5,3,4,5,2,4,5,1])
def encode_fixed(C,V):
    B=3*(V+3)+80;lut=[bytes(N.bits(t,3)) for t in range(8)];out=bytearray()
    for cl in C:
        t=bytearray([0])
        for i,b in cl:t.append(2 if b else 3);t.extend(bytes([4])*(i+1));t.append(5)
        t.append(1);r=B-len(t);assert r>=77
        k=3*r%8;t.extend(TA*((r-11*k)//8));t.extend(TB*k);assert len(t)==B
        out.extend(b''.join(lut[v] for v in t))
    return Q.mark(out)
def g_compiler(G):
    z=parse_graph(G)
    if z is None:return None
    A,k=z;m=len(A)
    def x(i,v):return 1+i*m+v
    def p(i,j):return 1+k*m+i*(m+1)+j
    V=1+k*m+k*(m+1);C=[]
    for i in range(k):
        C.append([(p(i,0),0)])
        for j in range(m):
            a,b,c=p(i,j),x(i,j),p(i,j+1)
            C += [[(a,0),(c,1)],[(b,0),(c,1)],[(a,1),(b,1),(c,0)]]
        C.append([(p(i,m),1)])
        for v,w in combinations(range(m),2):C.append([(x(i,v),0),(x(i,w),0)])
    for i,j in combinations(range(k),2):
        for v,w in product(range(m),repeat=2):
            C.append([(x(i,v),0),(x(j,w),0)] if v>=w or not A[v][w] else [(0,0),(0,1)])
    C.append([(V,1),(V,0)])
    return C,V,x,p
def graph_to_h(G):
    c=g_compiler(G)
    if c is None:return Q.mark(N.encode_formula([[]]))
    C,V,_,_=c;return encode_fixed(C,V)
def g_lift(G,w):
    ids=cdecode(G,w);z=parse_graph(G);c=g_compiler(G)
    if ids is None or z is None or c is None:return bytearray()
    A,k=z;m=len(A);C,V,x,p=c;a=[0]*(V+1)
    for i,v in enumerate(ids):
        a[x(i,v)]=1
        for j in range(m+1):a[p(i,j)]=int(v<j)
    return Q.mark(a)
def g_project(G,w):
    z=parse_graph(G);c=g_compiler(G);a=Q.unmark(w)
    if z is None or c is None or a is None:return bytearray()
    A,k=z;m=len(A);C,V,x,p=c
    if len(a)!=V+1:return bytearray()
    return Q.mark([a[x(i,v)] for i in range(k) for v in range(m)])

def all_group_candidates(F,G):
    # Enumerate actual literal-choice groups only. Every possible sorted clique
    # is of this form except the harmless size-one empty input (also covered).
    ts,L=parse_hist(F);n=len(ts);K=n+1
    for c in product(*(list(L[r]) if r in L else [n] for r in range(K))):
        yield cmark(K*K,[r*K+p for r,p in enumerate(c)])

forms=[[],[[]],[[(0,1)]],[[(0,1)],[(0,0)]],[[(1,0),(0,1)]],
       [[(0,1),(1,1)],[(1,0)]],[[(2,1)],[(0,0)]], [[(0,1),(0,0)],[(0,0)]]]
fwd=rev=total=0
for cs in forms:
    F=Q.mark(N.encode_formula(cs));G=h_to_graph(F);A,k=parse_graph(G)
    width=max((i+1 for c in cs for i,b in c),default=0)
    exists=False
    for a in product((0,1),repeat=width):
        w=Q.mark(a)
        if Q.val(F,w):
            u=h_lift(F,w);assert cval(G,u);assert Q.val(F,h_project(F,u));fwd+=1;exists=True
    hits=0
    for u in all_group_candidates(F,G):
        if cval(G,u):
            assert Q.val(F,h_project(F,u));rev+=1;hits+=1
    assert bool(hits)==exists
    # Actual graph group structure: no intra-group edges; inactive isolated.
    assert all(not A[i][j] for i in range(len(A)) for j in range(i//k*k,(i//k+1)*k))
    total+=len(G)
    print('historical tokens',len(Q.unmark(F))//3,'clique k',k,'vertices',len(A),'actual graph bits',len(G),'clique hits',hits,flush=True)
print('historical→clique valid lifts',fwd,'reverse genuine cliques',rev,'marked graph bits',total,flush=True)
# Exhaustively all tiny graph edge patterns and sorted witnesses; selected actual CNFs.
rawbits=hits=cases=0
for m in range(4):
    pairs=list(combinations(range(m),2))
    for bits in product((0,1),repeat=len(pairs)):
        A=[[0]*m for _ in range(m)]
        for (i,j),b in zip(pairs,bits):A[i][j]=A[j][i]=b
        for k in range(m+1):
            G=graph(A,k);H=graph_to_h(G);C,V,x,p=g_compiler(G)
            rawbits+=len(H)
            for ids in product(range(m),repeat=k):
                u=cmark(m,ids)
                good=cval(G,u)
                assert good==all(i<j and A[i][j] for i,j in combinations(ids,2))
                if good:
                    a=g_lift(G,u);assert Q.val(H,a);assert g_project(G,a)==u;hits+=1
                    # arbitrary unused padding bit flip remains a genuine witness
                    av=Q.unmark(a);av[0]^=1;av=Q.mark(av)
                    assert Q.val(H,av) and cval(G,g_project(G,av))
                else:
                    # Fill exact prefix OR values for arbitrary slot tuple:
                    # historical genuine Val must reject pair/ordering failures.
                    av=[0]*(V+1)
                    for i,v in enumerate(ids):
                        av[x(i,v)]=1
                        for j in range(m+1):av[p(i,j)]=int(v<j)
                    assert not Q.val(H,Q.mark(av))
                cases+=1
print('clique→historical actual witness cases',cases,'genuine lifts and padding variants',hits,'marked historical bits',rawbits,flush=True)
# Marked malformed and unmarked guards are distinct; reductions map to actual NO.
for F in (bytearray(),Q.mark([0]),Q.mark(N.bits(7,3))):
    A,k=parse_graph(h_to_graph(F));assert k==2 and not A[0][1]
for G in (bytearray(),Q.mark([1]),graph(((1,),),1),graph(((0,1),(0,0)),2),graph(((0,),),2)):
    H=graph_to_h(G);assert H==Q.mark(N.encode_formula([[]]));assert not Q.val(H,Q.mark([]))
print('malformed controls',8)
# Additional malformed/non-onehot arbitrary row assignments at actual reverse raw verifier.
wide=0
for edge in (0,1):
    G=graph(((0,edge),(edge,0)),2);H=graph_to_h(G);C,V,x,p=g_compiler(G)
    for bits in product((0,1),repeat=4):
        w=Q.mark(bits);a=[0]*(V+1)
        for i in range(2):
            for j in range(2):a[x(i,j)]=bits[2*i+j]
            for j in range(3):a[p(i,j)]=int(any(bits[2*i:2*i+j]))
        assert bool(Q.val(H,Q.mark(a)))==cval(G,w);wide+=1
print('non-onehot actual reverse witness cases',wide)
