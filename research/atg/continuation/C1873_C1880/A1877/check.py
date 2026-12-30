from pathlib import Path
import importlib.util,sys,itertools,random,os
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1877)

def xorclauses(vs,b):
    return [tuple((v,1-x) for v,x in zip(vs,bits)) for bits in itertools.product((0,1),repeat=len(vs)) if sum(bits)%2!=b]
def andclauses(x,y,z):
    return [tuple((v,1-b) for v,b in zip((x,y,z),bits)) for bits in itertools.product((0,1),repeat=3) if bits[2]!=(bits[0]&bits[1])]
def affine(A,n):
    B={}
    for x,b in A:
        while x:
            p=x.bit_length()-1
            if p in B:
                q,c=B[p];x^=q;b^=c
            else:B[p]=x,b;break
        else:assert not b
    def subst(seed,hom):
        for p,(x,b) in sorted(B.items()):
            if (x&seed).bit_count()%2 != (0 if hom else b):seed^=1<<p
        return seed
    return subst(0,False),[subst(1<<j,True) for j in range(n) if j not in B]
def basis(vs):
    B={}
    for v in vs:
        while v:
            p=v.bit_length()-1
            if p in B:v^=B[p]
            else:B[p]=v;break
    return list(B.values())
def projection(v,s):return sum(((v>>j)&1)<<k for k,j in enumerate(s))
def rows(a,K,s,cap):
    base=projection(a,s); B=basis(projection(v,s) for v in K)
    if len(B)>cap:raise ValueError('projection cap')
    for bits in itertools.product((0,1),repeat=len(B)):
        u=base
        for b,v in zip(bits,B):
            if b:u^=v
        yield {j:(u>>i)&1 for i,j in enumerate(s)}

# Actual parsed raw formula and checked gate declarations.
g=12; reps=6; n=g*(3+reps)
groups=[];defs={};clauses=[];coords=[]
for i in range(g):
    x,y,z=i*(3+reps)+0,i*(3+reps)+1,i*(3+reps)+2
    rr=tuple(range(z+1,z+1+reps)); coords.append((x,y,z,rr))
    defs[z]=(x,y);clauses.extend(andclauses(x,y,z))
    for q in rr:
        groups.append(((x,q),0));clauses.extend(xorclauses((x,q),0))
F=raw.encode(tuple(clauses))
C=set(raw.parse(F))
assert all(c in C for s,b in groups for c in xorclauses(s,b))
assert all(c in C for z,(x,y) in defs.items() for c in andclauses(x,y,z))
assert all(z>x and z>y for z,(x,y) in defs.items())
bad=C-{andclauses(*coords[0][:3])[0]}
assert not all(c in bad for z,(x,y) in defs.items() for c in andclauses(x,y,z))
a,K=affine([(sum(1<<v for v in s),b) for s,b in groups],n)

# Actual request DSL. Full operation graph, support computed, not provided.
nodes=[]
def node(op,*args):
    nodes.append((op,args));return len(nodes)-1
W={}
def witness(i):
    if i not in W:
        if i in defs:W[i]=node('and',*(witness(j) for j in defs[i]))
        else:W[i]=node('bit',i)
    return W[i]
A=[];B=[]
for i,(x,y,z,rr) in enumerate(coords):
    # Wide explicit raw word, affine compressed only after syntactic slicing.
    u=node('pack',witness(z),witness(x),*(witness(j) for j in rr))
    v=node('auth',0,u);A.append(v)
    # genuine adaptive whole-token-dependent argument
    w=node('pack',witness(y),v);B.append(node('auth',1,w))
large=node('auth',1,node('pack',*B))
supports=[]
for op,args in nodes:
    if op=='bit':s={args[0]}
    elif op=='auth':s=supports[args[1]].copy()
    else:s=set().union(*(supports[j] for j in args))
    supports.append(s)

key=[Ed25519PrivateKey.generate() for _ in range(3)]
memo={}; log=[]
def pack(*values):
    out=b''
    for v in values:
        if isinstance(v,int):v=bytes([v])
        out+=len(v).to_bytes(4,'big')+v
    return out
def auth(rank,arg):
    k=(rank,arg)
    if k in memo:return memo[k]
    # actual recursive lower-rank preprocessing; contributes to log count.
    if rank:
        v=auth(rank-1,pack(arg,b'first'))[0]
        auth(rank-1,pack(arg,v,b'second'))
    nonce=os.urandom(32)
    msg=pack(rank,arg,nonce)
    sig=key[rank].sign(msg)
    key[rank].public_key().verify(sig,msg)
    token=nonce+sig
    memo[k]=(token,len(log));log.append(k)
    return memo[k]

def evaluate(i,y,view,cache,allow=False):
    if i in cache:return cache[i]
    op,args=nodes[i]
    if op=='bit':v=y[args[0]]
    elif op=='and':v=evaluate(args[0],y,view,cache)&evaluate(args[1],y,view,cache)
    elif op=='pack':v=pack(*(evaluate(j,y,view,cache) for j in args))
    elif op=='auth':
        role,child=args
        k=(role,evaluate(child,y,view,cache))
        v=(auth(*k) if allow else view[k])[0]
    cache[i]=v
    return v

local_rows=0;site_tables={}
for v,(op,args) in enumerate(nodes):
    if op!='auth':continue
    support=sorted(supports[v])
    if v==large:
        try:list(rows(a,K,support,2))
        except ValueError:continue
        raise AssertionError('large cone accepted')
    # explicitly freeze only current call; evaluate predecessors using immutable memo
    table={}
    for y in rows(a,K,support,2):
        role,child=args;arg=evaluate(child,y,memo,{});k=(role,arg)
        table[k]=auth(*k);local_rows+=1
    site_tables[v]=table
before=dict(memo)
root=auth(2,b'ROOT')
root_birth=root[1]
assert all(t[1]<root_birth for t in before.values())
for i in range(20):auth(1,pack(b'future',bytes([i])))
assert all(memo[k]==v for k,v in before.items())
replays=0
for _ in range(180):
    y={}
    for x,yy,z,rr in coords:
        y[x]=rng.randrange(2);y[yy]=rng.randrange(2);y[z]=y[x]&y[yy]
        for q in rr:y[q]=y[x]
    # Independently verify actual original CNF clauses on actual raw full witness.
    assert all(any(y[v]==c for v,c in cl) for cl in raw.parse(F))
    for v in A+B:
        role,child=nodes[v][1]
        k=(role,evaluate(child,y,before,{}))
        assert k in site_tables[v]
        assert before[k][1]<root_birth
        assert evaluate(v,y,before,{})==evaluate(v,y,memo,{})
        replays+=1
assert local_rows==g*8
assert len(basis(projection(v,sorted(supports[large])) for v in K))==2*g
print(f'raw marked CNF: {n} coordinates, {len(C)} clauses; local nonlinear+affine rank<=2, joined rank={2*g}')
print(f'{local_rows} local rows frozen vs {2**(2*g)} joint projected rows; {len(log)} real signed token issues; {replays} replay checks')
print('Invalid verified gate and oversized adaptive cone rejected; all frozen keys precede parent and survive later memo growth.')
