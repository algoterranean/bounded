"""Original raw-CNF guarded 2SAT support family; native wrapper from C1201."""
from itertools import product
from pathlib import Path
from dataclasses import dataclass
import importlib.util,sys,random
HERE=Path(__file__).resolve().parent
p=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
sp=importlib.util.spec_from_file_location("native_wrapper1130",p)
N=importlib.util.module_from_spec(sp);sys.modules[sp.name]=N;sp.loader.exec_module(N)
def mark(w):return tuple(w)+(1,)
def unmark(w):return tuple(w[:-1]) if w and w[-1]==1 else None
def encode(cnf):return mark(N.encode_formula(cnf))
def verify(F,w):
    raw=unmark(F);a=unmark(w)
    return raw is not None and a is not None and N.raw_verify(raw,a)
def parse(F):
    raw=unmark(F)
    if raw is None or len(raw)%3:return None
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    i=0;out=[]
    while i<len(ts):
        if ts[i]!=0:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            s=ts[i]==2;i+=1;start=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==start or i>=len(ts) or ts[i]!=5:return None
            c.append((i-start-1,int(s)));i+=1
        if i==len(ts):return None
        i+=1;out.append(tuple(c))
    return tuple(out)
def width(C):return 1+max((j for c in C for j,_ in c),default=-1)
TAG0=((0,1),(0,0));TAG1=((0,0),(0,1));DELIM=((0,1),(0,0),(0,1))
MAGIC=(0,1,1,0,1)
def unary(x):return (1,)*x+(0,)
def header(k,C,U):
    bits=list(MAGIC+unary(k)+unary(len(C)))
    for c in C:
        bits.extend(unary(len(c)))
        for i,b in c:bits.extend(unary(i)+(b,))
    bits.extend(unary(len(U)))
    for i,b in U:bits.extend(unary(i)+(b,))
    return tuple(TAG1 if b else TAG0 for b in bits)+(DELIM,)
@dataclass
class Layout:
    m:int;k:int;bases:list;size:int
def make(X,k,C,U):
    m=len(X);C=tuple(tuple(c) for c in C);U=tuple(U)
    if k<0 or any(len(c)>2 for c in C) or any(not(0<=i<m+k and b in (0,1)) for c in C for i,b in c) or any(not(m<=i<m+k and b in (0,1)) for i,b in U):raise ValueError("bad params")
    fs=[parse(F) for F in X]
    if any(f is None for f in fs):raise ValueError("bad base")
    body=list(header(k,C,U));body.extend(tuple((i+1,b) for i,b in c) for c in C)
    body.extend(((i+1,b),) for i,b in U)
    off=1+m+k;bases=[]
    for j,f in enumerate(fs):
        n=width(f);bases.append((off,n))
        for c in f:body.append(((j+1,0),)+tuple((off+i,b) for i,b in c))
        off+=n
    body.append(((off-1,1),(off-1,0)))
    F=encode(body);L=Layout(m,k,bases,off)
    assert width(parse(F))==off
    return F,L
def decode(X,F):
    cs=parse(F)
    if cs is None:return None
    bits=[];i=0
    while i<len(cs) and cs[i]!=DELIM:
        if cs[i]==TAG0:bits.append(0)
        elif cs[i]==TAG1:bits.append(1)
        else:return None
        i+=1
    if i==len(cs) or tuple(bits[:len(MAGIC)])!=MAGIC:return None
    pos=len(MAGIC)
    def readn():
        nonlocal pos
        st=pos
        while pos<len(bits) and bits[pos]==1:pos+=1
        if pos==len(bits):raise ValueError()
        n=pos-st;pos+=1;return n
    def lit():
        nonlocal pos
        x=readn()
        if pos==len(bits):raise ValueError()
        b=bits[pos];pos+=1;return x,b
    try:
        k=readn();r=readn();C=[]
        for _ in range(r):
            n=readn()
            if n>2:return None
            C.append(tuple(lit() for _ in range(n)))
        U=tuple(lit() for _ in range(readn()))
        if pos!=len(bits):return None
        C=tuple(C);G,L=make(X,k,C,U)
        return (k,C,U,L) if G==tuple(F) else None
    except ValueError:return None
def holds(C,a):return all(any(a[i]==b for i,b in c) for c in C)
def graph(n,C):
    E=[set() for _ in range(2*n)]
    empty=False
    for c in C:
        if not c:empty=True;continue
        a=2*c[0][0]+c[0][1];b=2*c[-1][0]+c[-1][1]
        E[a^1].add(b);E[b^1].add(a)
    R=[]
    for a in range(2*n):
        reach={a};stack=[a]
        while stack:
            u=stack.pop()
            for v in E[u]-reach:reach.add(v);stack.append(v)
        R.append(reach)
    bad=empty or any(2*i+1 in R[2*i] and 2*i in R[2*i+1] for i in range(n))
    return E,R,bad
def conflict(R,U):
    q=[2*i+b for i,b in U]
    for a in q:
        for b in q:
            if (b^1) in R[a]:return (a,b)
    return None
def path(E,a,b):
    prev={a:None};stack=[a]
    while stack and b not in prev:
        u=stack.pop()
        for v in E[u]:
            if v not in prev:prev[v]=u;stack.append(v)
    assert b in prev
    out=[b]
    while prev[out[-1]] is not None:out.append(prev[out[-1]])
    return tuple(reversed(out))
def solve(n,C,U):
    E,R,bad=graph(n,C)
    if bad:return None,('base',)
    q=list(U);c=conflict(R,q)
    if c:
        a,b=c;return None,('unit',a,b,path(E,a,b^1))
    # Extend any consistent closure one variable at a time.
    a=[]
    for i in range(n):
        b=0 if conflict(R,q+[(i,0)]) is None else 1
        q.append((i,b));assert conflict(R,q) is None;a.append(b)
    assert holds(C,a) and all(a[i]==b for i,b in U)
    return tuple(a),None
def restricted(m,k,C,U,B):
    return solve(m+k,C,list(U)+[(j,0) for j in range(m) if not B[j]])
def lift(X,k,C,U,L,a,bank):
    if not holds(C,a) or not all(a[i]==b for i,b in U):return None
    v=[0]*L.size;v[1:1+L.m+k]=a
    for j,z in enumerate(a[:L.m]):
        if z:
            if j not in bank or not verify(X[j],bank[j]):return None
            off,n=L.bases[j];w=unmark(bank[j]);assert len(w)==n;v[off:off+n]=w
    return mark(v)
def project(X,F,w):
    obj=decode(X,F)
    if obj is None or not verify(F,w):return None
    k,C,U,L=obj;v=unmark(w);a=tuple(v[1:1+L.m+k]);out={}
    assert holds(C,a) and all(a[i]==b for i,b in U)
    for j,z in enumerate(a[:L.m]):
        if z:
            off,n=L.bases[j];w0=mark(v[off:off+n]);assert verify(X[j],w0);out[j]=w0
    return a,out
def extract_omitted(cert,a,m,B):
    typ,x,y,P=cert;assert typ=='unit'
    # Following a true implication path forces its final literal true.
    assert not (a[x//2]==x%2 and a[y//2]==y%2)
    return next(i//2 for i in (x,y) if i//2<m and i%2==0 and not B[i//2] and a[i//2]==1)
def disclosure(m,k,C,B):
    # B initial allowed mask, anchor0 protected and omitted.
    assert not B[0]
    n=m+k;P=C+(((0,0),),)
    E,R,bad=graph(n,P)
    if bad:return set(),set(),set(),True
    left={j for j in range(1,m) if not B[j]}
    controls=[(i,b) for i in range(m,n) for b in range(2) if conflict(R,[(i,b)]) is None]
    forced={j for j in left if conflict(R,[(j,0)]) is not None or any(conflict(R,[(j,0),u]) is not None for u in controls)}
    left-=forced
    edges={(i,j) for i in left for j in left if i<j and conflict(R,[(i,0),(j,0)]) is not None}
    cover=set()
    for e in sorted(edges):
        if not (set(e)&cover):cover.update(e)
    return forced|cover,forced,edges,False

def main():
    X=(encode((((0,1),),)),encode((((0,0),),((0,1),(0,0)))),encode((((1,1),),)))
    W=(mark((1,)),mark((0,)),mark((0,1)))
    assert all(verify(f,w) for f,w in zip(X,W))
    rng=random.Random(1510);cases=lifts=projects=conflicts=0
    for m in range(1,4):
        k=2;bb=X[:m]
        for _ in range(80):
            C=tuple(tuple((rng.randrange(m+k),rng.randrange(2)) for _ in range(rng.randrange(1,3))) for j in range(rng.randrange(8)))
            U=tuple((m+i,rng.randrange(2)) for i in range(k) if rng.randrange(2))
            F,L=make(bb,k,C,U);assert decode(bb,F)==(k,C,U,L)
            ambient=[a for a in product(range(2),repeat=m+k) if holds(C,a) and all(a[i]==b for i,b in U)]
            for B in product(range(2),repeat=m):
                a,cert=restricted(m,k,C,U,B)
                expected=[v for v in ambient if all(not v[j] or B[j] for j in range(m))]
                assert bool(expected)==(a is not None);cases+=1
                if a is not None:
                    w=lift(bb,k,C,U,L,a,{j:W[j] for j in range(m) if B[j]})
                    assert verify(F,w) and project(bb,F,w)[0]==a;lifts+=1
                for v in ambient:
                    w=lift(bb,k,C,U,L,v,{j:W[j] for j in range(m)})
                    vv,out=project(bb,F,w);assert vv==v;projects+=1
                    if a is None:
                        j=extract_omitted(cert,v,m,B);assert j in out and verify(bb[j],out[j]);conflicts+=1
    # Exact disclosure optimum against exhaustive target and mask enumeration.
    budget=0
    for _ in range(250):
        m=4;k=2;B=(0,0,0,0)
        C=tuple(tuple((rng.randrange(m+k),rng.randrange(2)) for _ in range(rng.randrange(1,3))) for j in range(rng.randrange(10)))
        reveal,forced,edges,bad=disclosure(m,k,C,B)
        targets=[tuple((m+i,b) for i,b in enumerate(t)) for t in product(range(2),repeat=k)]
        feasible=[U for U in targets if restricted(m,k,C,U,(0,1,1,1))[0] is not None]
        for D in product(range(2),repeat=m-1):
            D=(0,)+D;sel={j for j,x in enumerate(D) if x}
            covers=all(restricted(m,k,C,U,D)[0] is not None for U in feasible)
            assert covers==(bad or (forced<=sel and all(set(e)&sel for e in edges)));budget+=1
        if not bad:
            optimum=min(len(sel) for bits in product(range(2),repeat=m-1) for sel in [{j+1 for j,x in enumerate(bits) if x}]
                        if forced<=sel and all(set(e)&sel for e in edges))
            assert 0 not in reveal and len(reveal)<=2*optimum
    F,L=make(X[:2],0,(((0,1),(1,1)),),())
    assert decode(X[:2],encode(parse(F)+(((0,1),(0,0)),))) is None
    # Finite complete raw-word DFA fixture, built before execution.
    m=1;k=1;B=(0,);queries=[]
    for C,U in [((((0,1),(1,1)),),((1,0),)),((((0,1),(1,1)),),((1,1),)),((((0,0),),),((1,0),))]:
        F,L=make(X[:m],k,C,U);queries.append((F,restricted(m,k,C,U,B)[0] is not None))
    trie=[{}];accept=set()
    for F,ans in queries:
        if not ans:continue
        s=0
        for b in unmark(F):
            if b not in trie[s]:trie[s][b]=len(trie);trie.append({})
            s=trie[s][b]
        accept.add(s)
    sink=len(trie);trie.append({});q=len(trie)
    rows=tuple(tuple(N.Row(0 if a==0 else (q if s in accept else q+1) if a==3 else trie[s].get(a-1,sink),
                         (0,)*5+(2,)+(1,)*5) for a in range(4)) for s in range(q))
    assert all(r.dest<=q+1 and len(r.actions)==11 for rs in rows for r in rs)
    for F,ans in queries:
        raw=unmark(F);M=N.Machine(raw,5,q,lambda s,a,w:rows[s][a]);assert M.run(len(raw)+2)==(q if ans else q+1) and M.t==len(raw)+2
    print(cases,'2SAT solves;',lifts,'actual lifts;',projects,'actual projections;',conflicts,'NO dual omitted controls;',budget,'universal disclosure equivalence controls')
    print(q,'native states;',q*972,'fixed scan-replicated rows (factorized);',len(queries),'actual trajectories')
if __name__=='__main__':main()
