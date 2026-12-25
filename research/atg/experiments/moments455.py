"""G455 exact feature span acquisition controls, including real reverse append events."""
import itertools,random,sys,collections
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,table,V
from repeat414 import shorttrace
rng=random.Random(455)
def setup(M,r):
    mons=[s for s in range(1<<M) if s.bit_count()<=r];idx={s:k for k,s in enumerate(mons)}
    def phi(v):return sum(1<<k for k,s in enumerate(mons) if v&s==s)
    def lift(x,label):
        if label is None:return x
        j,b=label;mask=1<<j
        y=0
        for k,s in enumerate(mons):
            val=((x>>idx[s^mask])&1)*b if s&mask else (x>>k)&1
            y|=val<<k
        return y
    return mons,phi,lift
def setbit(v,label):
    if label is None:return v
    j,b=label;return (v&~(1<<j))|(b<<j)
def insert(basis,x):
    y=x
    while y:
        k=y.bit_length()-1
        if k not in basis:basis[k]=y;return True
        y^=basis[k]
    return False
def rank(xs):
    b={}
    for x in xs:insert(b,x)
    return len(b)
def saturate(graph,accept,M,r):
    mons,phi,lift=setup(M,r)
    piv=[{} for _ in graph];actual=[[] for _ in graph]
    start=phi(0);assert insert(piv[0],start)
    todo=collections.deque([(0,start,())]);actual[0].append((start,()))
    while todo:
        u,x,path=todo.popleft()
        for w,l in graph[u]:
            y=lift(x,l)
            if insert(piv[w],y):
                p=path+((u,w,l),);actual[w].append((y,p));todo.append((w,y,p))
    basis={};reps=[]
    for u in accept:
        for x,path in actual[u]:
            if insert(basis,x):reps.append((x,path))
    for x,path in reps:
        u=0;v=0
        for a,b,l in path:
            assert a==u and (b,l) in graph[a]
            u=b;v=setbit(v,l)
        assert u in accept and x==phi(v)
    return reps,sum(len(xs) for xs in actual)
def exhaust(graph,accept,M):
    done={(0,0)};todo=collections.deque(done)
    while todo:
        u,v=todo.popleft()
        for w,l in graph[u]:
            y=(w,setbit(v,l))
            if y not in done:done.add(y);todo.append(y)
    return {v for u,v in done if u in accept}
updates=graphs=0
for _ in range(300):
    M=rng.randrange(1,6);r=rng.randrange(1,M+1);_,phi,lift=setup(M,r)
    v=rng.randrange(1<<M);j=rng.randrange(M);b=rng.randrange(2)
    assert lift(phi(v),(j,b))==phi(setbit(v,(j,b)));updates+=1
    A=rng.randrange(2,8)
    graph=[[(rng.randrange(A),None if rng.random()<.2 else (rng.randrange(M),rng.randrange(2)))
            for k in range(rng.randrange(1,5))] for u in range(A)]
    accept={rng.randrange(A)}
    actual=exhaust(graph,accept,M);reps,acq=saturate(graph,accept,M,r)
    assert len(reps)==rank(phi(v) for v in actual)
    assert acq<=A*len(setup(M,r)[0]);graphs+=1

# Actual serialized native trie: read a positive unit-pin raw word, then emit
# its predetermined genuine dense answer while moving left from the right wall.
def machine(words,answers):
    children=[{}];leaf={}
    for F,a in zip(words,answers):
        u=0
        for bit in F:
            if bit not in children[u]:
                children[u][bit]=len(children);children.append({})
            u=children[u][bit]
        assert u not in leaf;leaf[u]=a
    states=[('start',)]+[('trie',u) for u in range(len(children))]
    for a in answers:
        states.extend(('emit',a,j) for j in range(1,len(a)))
    idx={st:i for i,st in enumerate(states)};q=len(states)
    def row(s,i,a,b):
        st=states[s];d=q+1;di=1;em=0
        if st[0]=='start':
            if i==0:d=idx['trie',0];di=2
        elif st[0]=='trie':
            u=st[1]
            if i in (1,2):
                child=children[u].get(str(i-1))
                if child is not None:d=idx['trie',child];di=2
            elif i==3 and u in leaf:
                ans=leaf[u];em=int(ans[0])+1;di=0
                d=q if len(ans)==1 else idx['emit',ans,1]
        else:
            _,ans,j=st;em=int(ans[j])+1;di=0
            d=q if j+1==len(ans) else idx['emit',ans,j+1]
        return d,a,b,di,1,1,em
    return table(q,row),q
M=8
vals=[0]+[1<<j for j in range(M)]
answers=[''.join(str(v>>j&1) for j in range(M)) for v in vals]
words=[cnf([[j+1 if a[j]=='1' else -(j+1)] for j in range(M)]) for a in answers]
e,q=machine(words,answers)
# The graph below is the trie of actual spatial append-label paths, not a claim
# this tiny controlled trie exhausts a general R446 native source.
graph=[[]];children={}
events_total=0
for F,a in zip(words,answers):
    z=shorttrace(e,F);assert z[-1][0]==q and z[-1][-1]==a and V(F,a)
    events=[]
    for h in range(len(z)-1):
        if len(z[h+1][-1])>len(z[h][-1]):
            events.append((z[h][1],h,len(z[h][-1]),int(z[h+1][-1][-1])))
    labels=[(j,b) for _,_,j,b in sorted(events)]
    assert [j for j,b in labels]==list(reversed(range(M)))
    events_total+=len(labels)
    u=0
    for label in labels:
        key=(u,label)
        if key not in children:
            children[key]=len(graph);graph.append([]);graph[u].append((children[key],label))
        u=children[key]
# all leaves represent precisely the known actual accepted source paths
accept={u for u,edges in enumerate(graph) if not edges}
ranks=[]
for r0 in (1,2,3):
    reps,_=saturate(graph,accept,M,r0);_,phi,_=setup(M,r0)
    assert len(reps)==rank(phi(v) for v in vals)==M+1
    ranks.append(len(reps))
# Concrete relative-degree escape: the fourth point has the affine moment
# relation with the other three, but its actual unit-pin CNF separates them.
_,phi,_=setup(2,1)
assert phi(3)==phi(0)^phi(1)^phi(2)
F=cnf([[1],[2]])
assert V(F,'11') and all(not V(F,a) for a in ('00','10','01'))
print(f"passed {updates} linear updates, {graphs} finite cyclic graph span controls, {len(words)} actual reverse-append native source words/{events_total} genuine events, degree1/2/3 ranks {ranks}, actual moment-relation verifier escape")
# Offline exact support extraction from the logarithmic affine output span:
# the actual controlled source has full affine hull but sparse outputs.
def supports(v):
    seen={0};todo=collections.deque([0])
    while todo:
        u=todo.popleft()
        if u in accept:return True
        for w,l in graph[u]:
            if l is not None:
                j,b=l
                if (v>>j)&1!=b:continue
            if w not in seen:seen.add(w);todo.append(w)
    return False
recovered={v for v in range(1<<M) if supports(v)}
assert recovered==set(vals)
# On the three-bit full source, four relative high-degree relations are
# witnessed by actual exact unit-pin native verifiers, hitting exact nullity.
_,phi,_=setup(3,1);P=[0,1,2,4];extras=[3,5,6,7]
rels=[]
for v in extras:
    support=[j for j in range(3) if v>>j&1]
    relation=(1<<v) | sum(1<<(1<<j) for j in support)
    if len(support)%2==0:relation|=1
    moment=0
    for u in range(8):
        if relation>>u&1:moment^=phi(u)
    assert moment==0
    rels.append(relation)
assert rank(rels)==len(extras)==8-rank(phi(v) for v in range(8))
for i,v in enumerate(extras):
    f=cnf([[j+1 if v>>j&1 else -(j+1)] for j in range(3)])
    assert all(not V(f,''.join(str(u>>j&1) for j in range(3))) for u in P+extras[:i])
    assert V(f,''.join(str(v>>j&1) for j in range(3)))
print("passed exact 256-candidate source membership scan (nine outputs), four actual independent relative moment-nullity escapes")
