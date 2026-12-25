"""L444 finite dyadic prefix/line-count and extension-elimination controls."""
from itertools import product

def bal(xs,op):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return (op,bal(xs[:k],op),bal(xs[k:],op))

def sub_depth(root,target):
    d=0
    while root!=target:
        assert isinstance(root,tuple) and root[0]=='or'
        root=root[1];d+=1
    return d

paths=0
for a in range(1,11):
    q=1<<a
    T=bal(list(range(q)),'or')
    for b in range(a+1):
        core=bal(list(range(1<<b)),'or')
        assert sub_depth(T,core)==a-b
        paths+=1

# A finite concrete circuit of extension definitions and expanded ordinary formula.
# Values and definition equations are tested independently on all base valuations.
def ev(x,v):
    if isinstance(x,str):return v[x]
    op,a,*rest=x
    if op=='not':return not ev(a,v)
    b=rest[0]
    return {'and':lambda: ev(a,v) and ev(b,v),'or':lambda:ev(a,v) or ev(b,v),'xor':lambda:ev(a,v)^ev(b,v)}[op]()
def expand(x,defs):
    if isinstance(x,str):return defs.get(x,x)
    return (x[0],*(expand(z,defs) for z in x[1:]))
ext=0
for n in range(2,10):
    eqs=[]
    for i in range(n):
        z=f'z{i}'
        prev=f'z{i-1}' if i else 'x'
        eqs.append((z,('xor',('and',prev,'y'),('or','x',prev))))
    ex={}
    for z,q in eqs:ex[z]=expand(q,ex)
    for x,y in product([False,True],repeat=2):
        v={'x':x,'y':y}; base=dict(v)
        for z,q in eqs:
            v[z]=ev(q,v)
            assert ev(ex[z],base)==v[z]
            ext+=1
print('L444 exact balanced prefix path cases',paths,'actual expanded extension-value checks',ext)
