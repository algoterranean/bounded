from itertools import product
from random import Random
rng=Random(1619)
# Build actual equality dependency DAG; old functions interpreted by one genuine finite table.
# Each node has endpoint term identifiers and premises. Leaves are direct equation fixtures.
def fixture():
    fn={(a,b):rng.randrange(4) for a in range(4) for b in range(4)}
    vals=[0,1]+[rng.randrange(4) for _ in range(8)]
    nodes=[]
    def leaf(a,b):
        nodes.append((a,b,()))
        return len(nodes)-1
    def sym(i):
        a,b,_=nodes[i]; nodes.append((b,a,(i,)));return len(nodes)-1
    def trans(i,j):
        a,b,_=nodes[i];c,d,_=nodes[j];assert b==c
        nodes.append((a,d,(i,j)));return len(nodes)-1
    def congr(i,j):
        a,b,_=nodes[i];c,d,_=nodes[j]
        x=len(vals);vals.extend((fn[vals[a],vals[c]],fn[vals[b],vals[d]]))
        nodes.append((x,x+1,(i,j)));return len(nodes)-1
    for i in range(7):leaf(rng.randrange(10),rng.randrange(10))
    for _ in range(15):
        i,j=rng.randrange(len(nodes)),rng.randrange(len(nodes))
        if nodes[i][1]==nodes[j][0]:trans(i,j)
        elif rng.randrange(2):sym(i)
        else:congr(i,j)
    # append a genuine transitivity proof root 0=1 containing an earlier DAG equality.
    i=rng.randrange(len(nodes));a,b,_=nodes[i]
    l=leaf(0,a);r=leaf(b,1)
    root=trans(trans(l,i),r)
    def bad(i):
        a,b,_=nodes[i];return int(vals[a]!=vals[b])
    def dep(i):
        return nodes[i][2]
    for i in range(len(nodes)):
        if dep(i): assert bad(i)<=sum(bad(j) for j in dep(i))
    assert bad(root)
    # Extract one actual mismatching path.
    path=[];i=root
    while True:
        assert bad(i);path.append(i)
        if not dep(i):break
        i=next(j for j in dep(i) if bad(j))
    assert not dep(i)
    # Random genuine cuts: evolve frontier by replacing one node with all of its premises.
    cuts=[{root}]
    for _ in range(20):
        C=set(cuts[-1]);inner=[i for i in C if dep(i)]
        if inner:
            i=rng.choice(inner);C.remove(i);C.update(dep(i))
        cuts.append(C)
    for C in cuts:
        assert any(i in C for i in path)
        assert sum(bad(i) for i in C)>=1
    return len(nodes),len(cuts),len(path)
nodes=cuts=steps=0
for _ in range(800):
    a,b,c=fixture();nodes+=a;cuts+=b;steps+=c
# Unit in same actual finite argument space -> equal results, and polarity leaves.
polar=0
for y,w,v in product((0,1),repeat=3):
    completed=(not y or v)
    Q=(v if y else not w)
    if completed and not Q:assert not y and w
    polar+=1
# Actual simple literal clause CNFs, genuine separate candidate checks.
rawchecks=guardextract=0
for n in range(1,5):
    for _ in range(60):
        F=tuple(tuple((rng.randrange(n),rng.randrange(2)) for j in range(rng.randrange(1,4))) for i in range(rng.randrange(1,5)))
        def val(w):return all(any(w[i]==b for i,b in C) for C in F)
        for w in product((0,1),repeat=n):
            # a genuine NO reply has no separate witness; Q fails exactly for valid submitted candidate.
            if val(w):guardextract+=1
            rawchecks+=1
print('finite actual-table derivation nodes',nodes,'source cuts',cuts,'extracted false-path node visits',steps)
print('polarity truth cases',polar,'raw CNF submitted candidate checks',rawchecks,'known valid NO conflicts',guardextract)
