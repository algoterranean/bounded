"""Proof-bearing original-coordinate preprocessing and generated tree DP."""
from pathlib import Path
from itertools import product,combinations
from collections import deque
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C2097_C2104/Z2099'))
from solve import clean,vars_of,yes,scc,reverse_lift
sys.path.insert(0,str(here.parents[1]/'C2017_C2024/G2020'))
from proof import Proof,S,N,verify

def resolve(P,i,j,v):
    if v<0:i,j,v=j,i,-v
    assert v in P.lines[i] and -v in P.lines[j]
    c=(P.lines[i]-{v})|(P.lines[j]-{-v})
    return P.index[c] if c in P.index else P.res(i,j,v)

def weak(P,i,c):
    c=frozenset(c);assert P.lines[i]<=c
    return P.index[c] if c in P.index else P.weak(i,c)

def graph(C):
    G={s*v:{} for v in vars_of(C) for s in (-1,1)}
    for c,row in C.items():
        if len(c)==2:
            x,y=c;G[-x][y]=row;G[-y][x]=row
    return G

def path(G,u,v):
    q=deque([u]);D={u:None}
    while q:
        x=q.popleft()
        if x==v:break
        for y in sorted(G[x]):
            if y not in D:D[y]=x;q.append(y)
    if v not in D:return None
    p=[v]
    while p[-1]!=u:p.append(D[p[-1]])
    return p[::-1]

def implication(P,G,u,v):
    assert u!=v
    c=frozenset((-u,v))
    if c in P.index:return P.index[c]
    p=path(G,u,v);assert p is not None
    row=G[u][p[1]]
    for x,y in zip(p[1:-1],p[2:]):
        if P.lines[row]==frozenset((-u,)):break
        row=resolve(P,row,G[x][y],x)
        row=weak(P,row,(-u,y))
    return weak(P,row,c)

def preprocess(P,C):
    C={tuple(c):P.index[frozenset(c)] for c in clean(C)};H=[];st={'scc_merges':0,'dp_steps':0}
    while C and () not in C:
        f=scc(list(C));G=graph(C)
        if f is None:
            v=next(v for v in vars_of(C) if path(G,v,-v) and path(G,-v,v))
            p=implication(P,G,v,-v);q=implication(P,G,-v,v);r=resolve(P,q,p,v)
            assert not P.lines[r]
            return 'no',C,H,st,r
        if any(f[v]!=v for v in vars_of(C)):
            old=vars_of(C);D={}
            for c,row in C.items():
                c2=tuple(sorted(set(f[x] for x in c)))
                if any(-x in c2 for x in c2):continue
                for x in c:
                    if f[x]!=x:row=resolve(P,row,implication(P,G,x,f[x]),x)
                assert P.lines[row]==frozenset(c2)
                D[c2]=row
            C=D;H.append(('scc',old,f));st['scc_merges']+=len(old)-len({abs(f[v]) for v in old})
            continue
        choice=None
        for v in vars_of(C):
            pos=[c for c in C if v in c];neg=[c for c in C if -v in c]
            if not pos or not neg or len(pos)==len(neg)==1:choice=v,pos,neg;break
        if choice is None:break
        v,pos,neg=choice;D={c:i for c,i in C.items() if v not in c and -v not in c}
        if pos and neg:
            c=tuple(sorted((set(pos[0])-{v})|(set(neg[0])-{-v})))
            if not any(-x in c for x in c):D[c]=resolve(P,C[pos[0]],C[neg[0]],v)
        assert sum(map(len,D))<=sum(map(len,C))
        C=D;H.append(('dp',v,pos,neg));st['dp_steps']+=1
    return ('no' if () in C else 'open'),C,H,st,C.get(())

def decomposition(C):
    # Coordinate instance of A2101 maximum-weight clause tree.
    supports=[{abs(x) for x in c} for c in C];m=len(C)
    assert m
    E={(i,j):supports[i]&supports[j] for i,j in combinations(range(m),2)}
    par=list(range(m));adj=[[] for _ in C]
    def f(i):
        while par[i]!=i:i=par[i]
        return i
    weight=0
    for (i,j),I in sorted(E.items(),key=lambda z:(-len(z[1]),z[0])):
        a,b=f(i),f(j)
        if a!=b:par[a]=b;adj[i].append(j);adj[j].append(i);weight+=len(I)
    def node(i,p):
        z=i
        for j in sorted(adj[i]):
            if j!=p:z=(z,node(j,i))
        return z
    total=set().union(*supports)
    defect=sum(map(len,supports))-weight-len(total)
    assert defect>=0
    h=max(len(set().union(*(supports[i]&supports[j] for j in adj[i]))) if adj[i] else 0 for i in range(m))
    return node(0,-1),h,defect

def blocker(A):return frozenset(-v if b else v for v,b in A.items())
def assignments(I):
    for w in product((0,1),repeat=len(I)):yield w,dict(zip(I,w))

def tree_solve(P,C,cap):
    if not C:return 'yes',{},None,{'width':0,'h':0,'defect':0}
    cs=list(C);U=[{abs(l) for l in c} for c in cs];root,h,delta=decomposition(cs)
    maxw=0
    def plan(t):
        nonlocal maxw
        if isinstance(t,int):I={t};parts=()
        else:
            A,B=map(plan,t);I=A[0]|B[0];parts=(A,B)
        inside=set().union(*(U[i] for i in sorted(I)))
        outside=set().union(*(U[i] for i in range(len(cs)) if i not in I))
        K=tuple(sorted(inside&outside));maxw=max(maxw,len(K))
        return I,K,t,parts
    node=plan(root);stats={'width':maxw,'h':h,'defect':delta}
    assert maxw<=h+delta
    if maxw>cap:return 'unknown',None,None,stats
    def run(t):
        ids,I,raw,parts=t;reach={};dead={}
        if isinstance(raw,int):
            cl=cs[raw]
            for k,a in assignments(I):
                avail=next((l for l in cl if abs(l) not in a or a[abs(l)]==int(l>0)),None)
                if avail is not None:
                    b=dict(a);b[abs(avail)]=int(avail>0);reach[k]=b
                else:
                    # No private literal can satisfy; all literals lie in I
                    # and are false, so raw clause subset of blocker.
                    dead[k]=weak(P,C[cl],blocker(a))
            return reach,dead
        A,B=parts;RA,DA=run(A);RB,DB=run(B);IA,IB=A[1],B[1]
        J=tuple(sorted((set(IA)|set(IB))-set(I)));assert set(I)<=set(IA)|set(IB)
        for k,a in assignments(I):
            rows={};chosen=None
            for z,b in assignments(J):
                full=a|b
                ka=tuple(full[v] for v in IA);kb=tuple(full[v] for v in IB)
                if ka in RA and kb in RB:
                    aa=RA[ka];bb=RB[kb]
                    assert all(aa[v]==bb[v] for v in aa.keys()&bb.keys())
                    assert all((aa|bb).get(v,x)==x for v,x in full.items())
                    chosen=aa|bb|full;break
                ref=DA[ka] if ka in DA else DB[kb]
                rows[z]=weak(P,ref,blocker(full))
            if chosen is not None:reach[k]=chosen;continue
            # Each child blocking clause was weakened to exact full union
            # blocker. Resolve extras in reverse order using actual prior refs.
            for j in reversed(range(len(J))):
                rows={z:resolve(P,rows[z+(0,)],rows[z+(1,)],J[j])
                      for z,_ in assignments(J[:j])}
            dead[k]=rows[()]
            assert P.lines[dead[k]]==blocker(a)
        return reach,dead
    R,D=run(node);assert not node[1]
    if () in R:
        a=R[()];a.update({v:0 for v in vars_of(cs) if v not in a})
        assert yes(cs,a);return 'yes',a,None,stats
    empty=D[()];assert not P.lines[empty]
    return 'no',None,empty,stats

def ordered_clean(C):
    # Preserve first actual clause occurrence order for alpha-invariant
    # generated-tree tie choices; sort literals only within each clause.
    out=[];seen=set()
    for row in C:
        c=tuple(sorted(set(row)))
        if c in seen or any(-l in c for l in c):continue
        seen.add(c);out.append(c)
    return out

def solve(C,n,cap=5,reduce=True):
    C=list(map(tuple,C));P=Proof([frozenset(c) for c in C],[])
    if reduce:z,D,H,st,r=preprocess(P,C)
    else:z,D,H,st,r='open',{tuple(c):P.index[frozenset(c)] for c in ordered_clean(C)},[],{},None
    if z!='no':
        z,a,r,st2=tree_solve(P,D,cap);st.update(st2)
        if z=='yes':
            w=reverse_lift(H,a,n);assert yes(C,dict(enumerate(w,1)))
            assert P.checked([frozenset(c) for c in D],list(D.values()))
            return z,w,P,list(D.values()),st
    if z=='unknown':
        assert P.checked([frozenset(c) for c in D],list(D.values()))
        return z,None,P,list(D.values()),st
    assert P.checked([frozenset()], [r]);return z,None,P,[r],st
