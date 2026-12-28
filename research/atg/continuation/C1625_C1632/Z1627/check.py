from random import Random
from itertools import product
rng=Random(1627)
def closure(terms,edges):
    p=list(range(len(terms)))
    def find(a):
        while p[a]!=a:
            p[a]=p[p[a]];a=p[a]
        return a
    def merge(a,b):
        a,b=find(a),find(b)
        if a==b:return False
        p[b]=a;return True
    for a,b in edges:merge(a,b)
    while True:
        seen={};changed=False
        for i,(f,args) in enumerate(terms):
            key=(f,tuple(find(j) for j in args))
            if key in seen:changed|=merge(i,seen[key])
            else:seen[key]=i
        if not changed:break
    return tuple(find(i) for i in range(len(terms)))
def collapsed(c):return c[0]==c[1]
def core(terms,O,Q):
    q=list(Q)
    assert collapsed(closure(terms,O+q))
    i=0
    while i<len(q):
        if collapsed(closure(terms,O+q[:i]+q[i+1:])):q.pop(i)
        else:i+=1
    return q
cases=essential=deleted=0
for _ in range(800):
    terms=[('0',()),('1',()),('a',()),('b',())]
    for i in range(4,9):
        f,arity=rng.choice((('s',1),('f',1),('g',2)))
        terms.append((f,tuple(rng.randrange(i) for _ in range(arity))))
    O=[tuple(rng.sample(range(2,9),2)) for __ in range(rng.randrange(4))]
    Q=[tuple(rng.sample(range(9),2)) for __ in range(6)]
    Q.extend(((0,2),(2,1))) # full diagram collapses by actual equality derivation
    q=core(terms,O,Q)
    assert collapsed(closure(terms,O+q))
    for i,(a,b) in enumerate(q):
        t=closure(terms,O+q[:i]+q[i+1:])
        assert not collapsed(t) and t[a]!=t[b]
        essential+=1
    deleted+=len(Q)-len(q);cases+=1
# Small joint-word Boolean constraints. They are equality fixtures, not native Q or EF.
def emit_joint(terms,edges):
    C=[]
    # Literal constants distinct.
    C.extend(((-1,), (2,)))
    for a,b in edges:
        C.extend(((-(a+1),b+1),(a+1,-(b+1))))
    # Actual equal arguments imply equal outputs of same symbol.
    for i,(f,args) in enumerate(terms):
        for j in range(i):
            g,args2=terms[j]
            if f!=g:continue
            scope=sorted(set(args+args2+(i,j)))
            for bits in product((0,1),repeat=len(scope)):
                v=dict(zip(scope,bits))
                if all(v[a]==v[b] for a,b in zip(args,args2)) and v[i]!=v[j]:
                    C.append(tuple((-(a+1) if v[a] else a+1) for a in scope))
    return C
def val(C,x):return all(any(x[abs(l)-1]==int(l>0) for l in cl) for cl in C)
joint=truth=0
for _ in range(200):
    terms=[('0',()),('1',()),('a',()),('b',()),('s',(2,)),('s',(3,)),('f',(4,)),('f',(5,))]
    O=[(2,3)] # coherent s equality then coherent f equality
    Q=[(0,6),(7,1),(2,4),(3,5)]
    q=core(terms,O,Q)
    C=emit_joint(terms,O+q)
    for bits in product((0,1),repeat=len(terms)):
        assert not val(C,bits)
        truth+=1
    joint+=1
# Opaque alias: s(a),s(b) with a=b must agree even if latter Q leaf absent.
terms=[('0',()),('1',()),('a',()),('b',()),('s',(2,)),('s',(3,))]
C=emit_joint(terms,[(2,3),(4,1)])
good=bad=0
for bits in product((0,1),repeat=len(terms)):
    if val(C,bits):
        assert bits[4]==bits[5]==1;good+=1
    elif bits[0]==0 and bits[1]==1 and bits[2]==bits[3] and bits[4]==1 and bits[5]==0:
        bad+=1
assert good and bad
print('ground core diagrams',cases,'essential retained leaves',essential,'deleted leaves',deleted)
print('joint Boolean equality CNF fixtures',joint,'truth cells',truth,'opaque coherent assignments',good,'opaque alias rejections',bad)
