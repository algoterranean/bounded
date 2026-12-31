"""Actual historical raw F -> marked Val or explicit native ER proof.
Backdoor Horn, dual and renamable Horn, with clause occurrence preserving proof DB.
Not a serialized historical decision machine.
"""
from pathlib import Path
from itertools import product,combinations
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2537_C2544/R2537'),str(R/'C2001_C2008/G2004')]
from native_prefix import encode_proof,check_er_native,parse_raw
import packed_q as Q
N=Q.N

def mark(raw): return bytes(raw)+b'\x01'
def width(f): return max((abs(p)for c in f for p in c),default=0)

def conflict_edges(f):
    return sorted({(x,y)for c in f for x,y in combinations(sorted({p for p in c if p>0}),2)})
def cover(E,k):
    if not E:return []
    if not k:return None
    for p in E[0]:
        a=cover([e for e in E if p not in e],k-1)
        if a is not None:return [p]+a
    return None
def min_cover(f):
    E=conflict_edges(f)
    for k in range(1+len({p for e in E for p in e})):
        b=cover(E,k)
        if b is not None:return sorted(b)
    raise AssertionError

def renaming(f):
    """Find renamable-Horn orientation with actual implication graph SCC.
    Orientation r_i means original truth value when renamed variable is true.
    No pair of distinct vars in a clause may both become positive.
    """
    W=width(f);V=[p for i in range(1,W+1)for p in (i,-i)]
    adj={p:[]for p in V};rev={p:[]for p in V}
    def edge(a,b):adj[a].append(b);rev[b].append(a)
    for C in f:
        for a,b in combinations(sorted(C),2):
            if abs(a)==abs(b):continue
            edge(a,-b);edge(b,-a)
    seen=set();order=[]
    def dfs(start):
        seen.add(start);stack=[(start,0)]
        while stack:
            x,j=stack[-1]
            if j==len(adj[x]):order.append(x);stack.pop();continue
            y=adj[x][j];stack[-1]=(x,j+1)
            if y not in seen:seen.add(y);stack.append((y,0))
    for x in V:
        if x not in seen:dfs(x)
    comp={};i=0
    for x in reversed(order):
        if x in comp:continue
        comp[x]=i;stack=[x]
        while stack:
            z=stack.pop()
            for y in rev[z]:
                if y not in comp:comp[y]=i;stack.append(y)
        i+=1
    if any(comp[j]==comp[-j]for j in range(1,W+1)):return None
    orient={j:(comp[j]>comp[-j])for j in range(1,W+1)}
    if not all(sum(orient[abs(p)]==(p>0)for p in C)<=1 for C in f):
        raise AssertionError('SCC topological orientation')
    return orient

class ProofDB:
    def __init__(self,f):self.db=list(map(frozenset,f));self.recs=[]
    def weakening(self,i,c):
        c=frozenset(c);assert self.db[i]<=c
        if self.db[i]==c:return i
        self.recs.append(['w',i,sorted(c)]);self.db.append(c);return len(self.db)-1
    def res(self,i,j,p):
        A,B=self.db[i],self.db[j]
        assert p in A and -p in B
        C=(A-{p})|(B-{-p})
        self.recs.append(['s',i,j,p,sorted(C)]);self.db.append(C);return len(self.db)-1
    def encoded(self,i):
        assert not self.db[i]
        return encode_proof(self.recs,i)

def horn_branch(f,db,B,sigma,orient):
    """Either full assignment or exact blocking clause index.
    Every derived Horn unit carries D_sigma. Original clauses and
    all references preserve literal occurrence identities.
    """
    D=frozenset(-j if sigma[j] else j for j in B)
    rules=[]
    for i,C in enumerate(f):
        if any(abs(p)in sigma and sigma[abs(p)]==(p>0)for p in C):continue
        core=frozenset(p for p in C if abs(p)not in sigma)
        head=[p for p in core if orient[abs(p)]==(p>0)]
        assert len(head)<=1
        body=set(core)-set(head)
        # renamed negative p is false iff its opposite was forced true
        rules.append((i,body,head[0]if head else None,core))
    forced={}
    while True:
        progress=False
        for origin,body,head,core in rules:
            if not all(-p in forced for p in body):continue
            if head is not None and head in forced:continue
            ci=db.weakening(origin,core|D)
            for p in sorted(body):ci=db.res(ci,forced[-p],p)
            assert db.db[ci]==(D|({head}if head is not None else set()))
            if head is None:return None,ci
            forced[head]=ci;progress=True
        if not progress:
            assign={j:sigma[j] if j in sigma else orient[j]==((j if orient[j] else -j) in forced) for j in range(1,width(f)+1)}
            # when renamed variable false, original truth value = not orient.
            assert all(any(assign[abs(p)]==(p>0) for p in C) for C in f)
            return bytes([int(assign[j])for j in range(1,width(f)+1)]+[1]),None

def produce(raw,mode='auto'):
    f=parse_raw(raw);db=ProofDB(f)
    orient=renaming(f) if mode=='auto' else None
    B=[] if orient is not None else min_cover(f)
    if orient is None:orient={j:True for j in range(1,width(f)+1)}
    blocked={}
    for ss in product((False,True),repeat=len(B)):
        w,i=horn_branch(f,db,B,dict(zip(B,ss)),orient)
        if w is not None:
            assert N.raw_verify(raw[:-1],w[:-1])
            return bytes([1])+w,len(B),len(db.recs)
        blocked[ss]=i
    # all assignments rejected: eliminate B from exact branch blockers
    for j in reversed(B):
        new={}
        for prefix in sorted({s[:-1]for s in blocked}):
            new[prefix]=db.res(blocked[prefix+(False,)],blocked[prefix+(True,)],j)
        blocked=new
    proof=db.encoded(blocked[()])
    assert check_er_native(raw,proof)
    return bytes([0])+proof,len(B),len(db.recs)
