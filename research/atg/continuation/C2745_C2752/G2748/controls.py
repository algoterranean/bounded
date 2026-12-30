"""Actual source-aware recovery and deletion of key-dependent prefix.
Toy parity PRF family only tests literal native codec, not cryptography."""
from pathlib import Path
import sys,ast,random
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import *
from compiler import physical
old=BASE/'C2737_C2744/G2740/controls.py'
ns=globals()
names={'live_count','key_reply','key_native','toy'}
exec(compile(ast.Module(body=[x for x in ast.parse(old.read_text()).body if isinstance(x,ast.FunctionDef) and x.name in names],type_ignores=[]),str(old),'exec'),ns)

N,G,L=16,32,4;M=N*G;w=(N+G).bit_length();checks=0;distinct=set();rng=random.Random(2748)
# Recovery is source-aware: given actual raw first reply, extract key,
# compile corresponding hardwired circuit, verify literal generator equality.
# All padded key values, plus malformed arbitrary first replies, are tested.
for c in [key_reply(N,G,L,k).pack(G) for k in range(1<<L)]+[rng.getrandbits(2*w*G) for _ in range(12)]:
    k=key_native(c,w,L);p=toy(N,G,L,k);cp=p.pack(G);Y=0
    for x in range(M):
        expected=(((x&(k&7)).bit_count()^((k>>3)&1))&1)
        assert physical(N,G,cp,x)==expected
        Y|=expected<<x;checks+=1
    distinct.add(Y)
print('actual source-aware inverse valid even arbitrary numeric history',28,'physical equality checks',checks,'distinct targets',len(distinct))
# Canonical source pruning: actual legal chosen prefix c0 carrying zero key,
# then c1 generated from key. These exact replies can replace both moves.
c0=key_reply(N,G,L,0).pack(G);c1=toy(N,G,L,key_native(c0,w,L)).pack(G)
assert all(physical(N,G,c0,x)==0 and physical(N,G,c1,x)==0 for x in range(M))
print('canonical two-reply deletion actual prefix identities',2*M)

# Small actual total-generator game with hard final parity5 omitted. Enumerate
# all possible semantic effects of each gate, including forward refs zero.
N,G=5,3;M=1<<N;mask=(1<<M)-1
inputs=tuple(sum(1<<j for j in range(M) if j>>i&1) for i in range(N))
possible=set();visited=0
def gen(state,rows):
    global visited
    if len(rows)==G:possible.add(state[-1]);visited+=1;return
    # Any forward or unavailable ref is semantically equal to false.
    wires=state+(0,)
    for a in range(len(wires)):
        for b in range(len(wires)):
            gen(state+(mask^(wires[a]&wires[b]),),rows+[(a,b)])
gen(inputs,[])
parity=sum(1<<j for j in range(M) if j.bit_count()%2)
assert parity not in possible
# Actual first replies evaluate zero; code-sensitive second target is NOT x0
# or NOT x1 based on first parent low bit. Both source-aware inverses valid.
def first_zero(p):
    d=DAG(N);a=d.neg(p);b=d.nand(p,a);d.neg(b);return d.pack(G)
def second_inv(c):
    w=(N+G).bit_length();p=c&1
    d=DAG(N);v=d.neg(p);d.neg(d.neg(v));return d.pack(G)
for p in [0,1,2,3,4]:
    c=first_zero(p);q=second_inv(c)
    for j in range(M):
        assert physical(N,G,c,j)==0
        assert physical(N,G,q,j)==1-((j>>(p&1))&1)
assert physical(N,G,second_inv(first_zero(0)),0)==1
print('actual small total prefix game complete semantic descriptions',visited,'range size',len(possible),'hard final parity omitted',True,'prefix moves removable',2)

# Same-size raw history holding whole expanded PRF prefix, rather than key.
# Payload values in each parent field are legal by row index >= 2^q.
def payload_reply(N,G,word):
    u=G.bit_length()-1;q=u-2;start=G//4;L=2*q*(G-3-start)
    assert 0<=word<1<<L
    d=DAG(N)
    for j in range(start):d.nand(0,0)
    mask=(1<<q)-1
    for j in range(start,G-3):
        i=2*(j-start)*q;d.nand((word>>i)&mask,(word>>(i+q))&mask)
    a=d.neg(0);b=d.nand(0,a);d.neg(b)
    return d,L,q,start
N2,G2=32,1024;w2=(N2+G2).bit_length();L2=2*(G2.bit_length()-3)*(G2-3-G2//4);rng=random.Random(2748)
for trial in range(8):
    word=rng.getrandbits(L2);d,l,q,start=payload_reply(N2,G2,word);c=d.pack(G2)
    got=0
    for j in range(start,G2-3):
        for b in range(2):got|=((c>>(w2*(2*j+b)))&((1<<q)-1))<<(q*(2*(j-start)+b))
    assert got==word
    for x in range(8):assert physical(N2,G2,c,x)==0
print('whole payload native roundtrips',8,'payload bits each',L2,'actual zero replies',64)

# Effective range: rooted DFS encodes only reachable gates after restricting
# high external inputs and invalid earlier-wire refs to constant zero.
def encode_dfs(N,ell,rs):
    seen={};seq=[]
    def visit(p,limit):
        if p>=limit or (ell<=p<N):seq.append(('r',ell));return
        if p<N:seq.append(('r',p));return
        if p in seen:seq.append(('r',ell+1+seen[p]));return
        seen[p]=len(seen);seq.append(('n',))
        left,right=rs[p-N];visit(left,p);visit(right,p)
    visit(N+len(rs)-1,N+len(rs))
    return seq,len(seen)
def decode_eval(seq,ell,x):
    it=iter(seq);vals={};count=0
    def visit():
        nonlocal count
        t=next(it)
        if t[0]=='r':
            p=t[1]
            return (x>>p)&1 if p<ell else (0 if p==ell else vals[p-ell-1])
        i=count;count+=1;v=1-visit()*visit();vals[i]=v;return v
    y=visit();assert next(it,None) is None;return y
checks=0
for N,ell,G in [(5,3,4),(8,4,7),(12,5,12)]:
    w=(N+G).bit_length()
    for _ in range(100):
        rs=[(rng.randrange(1<<w),rng.randrange(1<<w)) for j in range(G)]
        c=sum(p<<(w*(2*j+b)) for j,row in enumerate(rs) for b,p in enumerate(row))
        seq,h=encode_dfs(N,ell,rs)
        assert h<=G and len(seq)==2*h+1 and sum(t[0]=='r' for t in seq)==h+1
        for x in range(1<<ell):
            assert decode_eval(seq,ell,x)==physical(N,G,c,x);checks+=1
print('rooted effective graph encode/decode literal historical checks',checks)
for u in range(32,81):
    G=1<<u;t=G//4;L=2*(3*t-3)*(u-2);B=(G+1)*(u+1)+2*G+1+u+1
    assert L>=B+G
print('exact effective count exponent gaps',49)
