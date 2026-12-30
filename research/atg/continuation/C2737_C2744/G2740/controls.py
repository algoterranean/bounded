"""Actual all-live key-bearing first replies and toy keyed second tables.
Toy family calibrates codec only, NOT PRF security evidence."""
from pathlib import Path
import sys,ast,random
from fractions import Fraction
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2673_C2680/D2674'))
from finite_state import *
from arith_compiler import *
from compiler import physical
src=BASE/'C2673_C2680/D2674/controls.py'
names={'pack_bytes','physical_bytes'}
exec(compile(ast.Module(body=[n for n in ast.parse(src.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(src),'exec'),globals())

def live_count(d):
    reached=set();todo=[d.n+len(d.rows)-1]
    while todo:
        p=todo.pop()
        if p>=d.n and p not in reached:reached.add(p);todo.extend(d.rows[p-d.n])
    return len(reached)

def key_reply(N,G,L,k):
    d=DAG(N);v=0
    for j in range(G-3):v=d.nand(v,(k>>(L-1-j))&1 if j<L else 0)
    a=d.neg(v);b=d.nand(v,a);d.neg(b)
    assert live_count(d)==G
    return d

def key_native(c,w,L):
    z=0
    for i in range(L):
        b=0
        for j in range(L):b=1 if b else ((c>>(w*(2*j+1)))&1 if i<=j<i+1 else 0)
        z=2*z+b
    return z

def toy(N,G,L,k):
    d=DAG(N);z,o=d.consts();y=o if k>>(L-1)&1 else z
    for i in range(L-1):
        if k>>i&1:y=d.xor(y,i)
    y=d.band(y,o)
    assert len(d.rows)+2<=G
    p=d.clone();missing=G-len(p.rows)
    if missing%2:
        a=p.neg(y);b=p.nand(y,a);y=p.nand(a,b);missing-=3
    for _ in range(missing//2):y=p.neg(p.neg(y))
    return p

N,G,L=16,32,4;M=N*G;w=(N+G).bit_length();tables=set();checks=0
for k in range(1<<L):
    d=key_reply(N,G,L,k);c=d.pack(G)
    assert key_native(c,w,L)==k
    p=toy(N,G,L,k);cp=p.pack(G);Y=0
    for x in range(M):
        assert physical(N,G,c,x)==0
        y=physical(N,G,cp,x)
        assert y==(((x&(k&7)).bit_count()^((k>>3)&1))&1)
        Y|=y<<x;checks+=2
    tables.add(Y)
assert len(tables)==1<<L
print('actual all-live first replies',1<<L,'exact extracted keys',1<<L,'native first+second checks',checks,'distinct actual second target tables',len(tables))
# Exact rational inequality on menus not used by the independent-copy test.
rng=random.Random(2740);count=0
for _ in range(2000):
    weights=[rng.randrange(1,50) for _ in range(rng.randrange(1,24))];n=sum(weights)
    p=[Fraction(a,n) for a in weights];S=rng.sample(range(len(p)),rng.randrange(1,len(p)+1));mass=sum(p[i] for i in S);col=sum(a*a for a in p)
    assert mass*mass<=len(S)*col;count+=1
print('exact collision/menu inequalities',count)
