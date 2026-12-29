"""Actual raw free-order and repeated-coordinate decision DAG certificate fixture."""
from pathlib import Path
import importlib.util,sys,itertools,random,struct
from functools import lru_cache
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1956);sk=Ed25519PrivateKey.from_private_bytes(rng.randbytes(32));pk=sk.public_key()
def msg(F):return b'G1956'+struct.pack('>I',len(F))+bytes(F)
def bits(n,i):return tuple((i>>(n-1-j))&1 for j in range(n))
def val(F,x):return P.verify(F,P.mark(tuple(x)))
def less(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b);C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def lift_less(F,w,z):
    x=P.unmark(z);y=P.unmark(w);i=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:i]==y[:i] and x[i]==0 and y[i]==1
    v=P.mark(x+tuple(int(j==i) for j in range(len(x))))
    assert P.verify(less(F,w),v);return v
class DAG:
    def __init__(self,m):self.m=m;self.nodes=[];self.intern={}
    def add(self,n):
        if n not in self.intern:self.intern[n]=len(self.nodes);self.nodes.append(n)
        return self.intern[n]
    def leaf(self,k,i=-1):return self.add((k,i))
    def node(self,j,l,h):return self.add(('v',j,l,h))
    def repeats(self):
        desc=[];R=set()
        for ix,n in enumerate(self.nodes):
            if n[0]!='v':desc.append(set());continue
            _,j,l,h=n;assert 0<=j<self.m and 0<=l<ix and 0<=h<ix
            ds=desc[l]|desc[h]
            if j in ds:R.add(j)
            desc.append(ds|{j})
        return sorted(R)
    def reach(self,root,targets,pins,R=None):
        if R is None:R=self.repeats()
        missing=[j for j in R if j not in pins]
        for b in itertools.product((0,1),repeat=len(missing)):
            fixed=pins|dict(zip(missing,b))
            @lru_cache(None)
            def rec(i):
                n=self.nodes[i]
                if n[0]!='v':return i in targets
                _,j,l,h=n
                if j in fixed:return rec((l,h)[fixed[j]])
                return rec(l) or rec(h)
            if rec(root):return True
        return False
    def eval(self,root,w):
        while self.nodes[root][0]=='v':
            _,j,l,h=self.nodes[root];root=(l,h)[w[j]]
        return root
    def minword(self,root,R=None):
        A={i for i,n in enumerate(self.nodes) if n[0]=='A'}
        if R is None:R=self.repeats()
        if not self.reach(root,A,{},R):return None
        p={}
        for j in range(self.m):
            p[j]=0 if self.reach(root,A,p|{j:0},R) else 1
        w=tuple(p[j] for j in range(self.m));assert self.eval(root,w) in A;return w

def falsepins(c):
    p={}
    for j,b in c:
        if j in p and p[j]!=1-b:return None
        p[j]=1-b
    return p

def certify(D,root,F,guards,budget=99):
    R=D.repeats()
    if len(R)>budget:return False
    C=P.parse(F);A={i for i,n in enumerate(D.nodes) if n[0]=='A'}
    for c in C:
        p=falsepins(c)
        if p is not None and D.reach(root,A,p,R):return False
    for i,n in enumerate(D.nodes):
        if n[0]=='C':
            if not(0<=n[1]<len(C)) or any(D.reach(root,{i},{j:b},R) for j,b in C[n[1]]):return False
        if n[0]=='H':
            if n[1] not in guards:return False
            for c in guards[n[1]]:
                p=falsepins(c)
                if p is not None and D.reach(root,{i},p,R):return False
    return True

def select_tree(D,k,offset,leaf,i=0,j=0):
    if j==k:return leaf(i)
    l=select_tree(D,k,offset,leaf,2*i,j+1);h=select_tree(D,k,offset,leaf,2*i+1,j+1)
    return D.node(offset+j,l,h)

half_cases=half_raw=half_words=states=compact_nodes=0
for k in (1,2,3,4,5):
    m=2**k;n=m+k;C=[]
    for i in range(m):C.append(tuple((m+j,1-b) for j,b in enumerate(bits(k,i)))+((i,1),))
    F=P.encode(tuple(C));assert P.width(P.parse(F))==n
    D=DAG(n);A=D.leaf('A');r=select_tree(D,k,m,lambda i:D.node(i,D.leaf('C',i),A))
    assert D.repeats()==[] and certify(D,r,F,{},0)
    w=D.minword(r);assert w==(0,)*(m-1)+(1,)+(1,)*k and val(F,w)
    if m<=8:
        W=[x for x in itertools.product((0,1),repeat=n) if val(F,x)]
        assert len(W)==2**(n-1) and w==min(W);half_words+=len(W)
        residual={tuple(x) for x in itertools.product((0,1),repeat=m)};assert len(residual)==2**m;states+=len(residual)
    else:
        for j in range(50):
            x=tuple(rng.randrange(2) for _ in range(m));i=rng.randrange(m);z=x+bits(k,i)
            assert val(F,z)==bool(x[i]) and (D.nodes[D.eval(r,z)][0]=='A')==bool(x[i])
    half_cases+=1;half_raw+=len(F);compact_nodes+=len(D.nodes)

# Model-specific gated unique toy preimages; raw data blocks FIRST, selector LAST.
models=solutions=hidden_proj=early=signatures=nodes=negative=0
for k,b in ((1,2),(2,2),(2,3)):
    m=2**k;offset=m*b;n=offset+k;Xs=[rng.randrange(2**b) for _ in range(m)];C=[]
    for i in range(m):
        guard=tuple((offset+j,1-z) for j,z in enumerate(bits(k,i)))
        for j,v in enumerate(bits(b,Xs[i])):C.append(guard+((i*b+j,v),))
    F=P.encode(tuple(C));assert P.width(P.parse(F))==n
    for S in ({0},{m-1},{0,m-1},set()):
        D=DAG(n);A=D.leaf('A');guards={}
        def leaf(i):
            if i not in S:
                guards[i]=[((offset+j,v),) for j,v in enumerate(bits(k,i))]
                return D.leaf('H',i)
            tail=A
            for j,v in reversed(list(enumerate(bits(b,Xs[i])))):
                bad=D.leaf('C',i*b+j);tail=D.node(i*b+j,tail if v==0 else bad,tail if v==1 else bad)
            return tail
        r=select_tree(D,k,offset,leaf);assert certify(D,r,F,guards,0);w=D.minword(r)
        if not S:
            assert w is None;negative+=1;pk.verify(sk.sign(msg(F)),msg(F))
            continue
        assert w and val(F,w)
        allsat=[x for x in itertools.product((0,1),repeat=n) if val(F,x)]
        accept=[x for x in allsat if sum(v<<(k-1-j) for j,v in enumerate(x[offset:])) in S]
        assert w==min(accept);solutions+=len(accept)
        c=sk.sign(msg(less(F,P.mark(w))));pk.verify(c,msg(less(F,P.mark(w))));signatures+=1
        earlier=[z for z in allsat if z<w]
        for z in earlier[:10]:
            i=sum(v<<(k-1-j) for j,v in enumerate(z[offset:]));assert i not in S
            assert D.nodes[D.eval(r,z)]==('H',i) and z[i*b:(i+1)*b]==bits(b,Xs[i]);hidden_proj+=1
            q=lift_less(F,P.mark(w),P.mark(z));assert P.verify(less(F,P.mark(w)),q);early+=1
        models+=1;nodes+=len(D.nodes)

# Arbitrary raw clause tests with repeats. DAG directly walks each clause until true.
def clause_dag(F,m):
    C=P.parse(F);D=DAG(m);tail=D.leaf('A')
    for i,cl in reversed(list(enumerate(C))):
        bad=D.leaf('C',i);yes=tail;root=bad
        for j,b in reversed(cl):root=D.node(j,yes if b==0 else root,yes if b==1 else root)
        tail=root
    return D,tail
F=P.encode((((0,0),),((0,1),)));D,r=clause_dag(F,1);A={i for i,n in enumerate(D.nodes) if n[0]=='A'}
assert D.reach(r,A,{},[]) and not D.reach(r,A,{},D.repeats()) and D.repeats()==[0]
assert not certify(D,r,F,{},0) and certify(D,r,F,{},1)
repeat_cases=repeat_words=pin_checks=0
for _ in range(60):
    m=5;C=[]
    for j in range(rng.randrange(1,7)):
        vs=rng.sample(range(m),rng.randrange(1,4));C.append(tuple((i,rng.randrange(2)) for i in vs))
    C.append(((m-1,0),(m-1,1)));F=P.encode(tuple(C));D,r=clause_dag(F,m);R=D.repeats();assert certify(D,r,F,{},len(R))
    W=[x for x in itertools.product((0,1),repeat=m) if val(F,x)];assert D.minword(r,R)==(min(W) if W else None)
    A={i for i,n in enumerate(D.nodes) if n[0]=='A'}
    for j in range(m):
        for v in (0,1):assert D.reach(r,A,{j:v},R)==any(x[j]==v for x in W);pin_checks+=1
    repeat_cases+=1;repeat_words+=len(W)
print(f'{half_cases} actual half-dense raw selector families, {half_raw} raw bits, {compact_nodes} free-order nodes, {half_words} exhaustive true words, {states} distinct exact residual truth functions in small original-order prefixes')
print(f'{models} authenticated gated selector fixtures, {nodes} graph nodes, {solutions} actual accepted words, {hidden_proj} earlier hidden projections/{early} exact Less lifts, {signatures} genuine comparator signatures, {negative} all-hidden negative signatures')
print(f'{repeat_cases} arbitrary raw reread clause DAGs, {repeat_words} true words, {pin_checks} exact constrained pin comparisons, 1 contradictory inconsistent-path rejection')
print('Actual raw syntax and genuine signed comparator fixtures; toy preimages not cryptographic evidence, no full native/model compiler.')
